module DGamma.CP5CanonicalOccurrencePositions

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalInputRoster
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalScopeOrder
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5R216OriginalRelease
import DGamma.CP5RetirementHistorySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 memberIndex : {a : Type} -> {x : a} -> {items : List a} -> Elem x items -> Nat
memberIndex Here = Z
memberIndex (There later) = S (memberIndex later)

||| Exact ordinal alignment from the decoded word to a typed native edge.
||| Unlike action equality alone, a membership path selects its own copy
||| among equally labelled retirements and advances.
export
0 locateDecodedID : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, end : SystemState name key value world error} ->
  (label : Nat -> Action name key value world error) -> (ids : List Nat) -> {trace : Transitions initial end} ->
  CanonicalWord ne ke (map label ids) trace -> (i : Nat) -> (member : Elem i ids) ->
  (hit : LocatedActionOccurrence (label i) trace ** locatedActionOrdinal hit = memberIndex member)
locateDecodedID label [] _ i none = void (uninhabited none)
locateDecodedID {ne} {ke} label (head :: tail) (WordStep {first} {middle} _ tag checked rest next) _ Here =
  (MkLocatedActionOccurrence first middle NoTransitions (Fired ne ke (label head) tag checked) rest Refl Refl ** Refl)
locateDecodedID {ne} {ke} label (head :: tail) (WordStep _ tag checked rest next) i (There member) =
  case locateDecodedID label tail next i member of
    (MkLocatedActionOccurrence before afterState history picked suffix same split ** exact) =>
      (MkLocatedActionOccurrence before afterState (MoreTransitions (Fired ne ke (label head) tag checked) history)
        picked suffix same (cong (MoreTransitions (Fired ne ke (label head) tag checked)) split) ** cong S exact)

||| To prove the static chronology it suffices to refute every predecessor
||| edge from an occurrence at the same or a later physical position.
export
0 chronologyByPositions : (edge : Nat -> Nat -> Bool) -> (word : List Nat) ->
  ((from, to : Nat) -> (source : Elem from word) -> (target : Elem to word) -> LTE (memberIndex target) (memberIndex source) ->
    edge from to = False) -> Chronology edge word
chronologyByPositions edge [] absent = ChronologyEnd
chronologyByPositions edge (head :: tail) absent = ChronologyStep
  (\from, source => absent from head source Here LTEZero)
  (chronologyByPositions edge tail (\from, to, source, target, notEarlier => absent from to (There source) (There target) (LTESucc notEarlier)))

export
0 allSlotIDsIncrease : (start, count : Nat) -> ByOrdinal id start (numberSlots start count)
allSlotIDsIncrease start Z = NoOrdinals
allSlotIDsIncrease start (S n) = NextOrdinal reflexive (allSlotIDsIncrease (S start) n)

export
0 increasingFilteredIDs : (test : Nat -> Bool) -> (word : List Nat) -> {floor : Nat} ->
  ByOrdinal id floor word -> ByOrdinal id floor (filter test word)
increasingFilteredIDs test [] NoOrdinals = NoOrdinals
increasingFilteredIDs test (head :: rest) (NextOrdinal earlier later) with (test head)
  increasingFilteredIDs test (head :: rest) (NextOrdinal earlier later) | False = weakenFloor (lteSuccRight earlier) (increasingFilteredIDs test rest later)
  increasingFilteredIDs test (head :: rest) (NextOrdinal earlier later) | True = NextOrdinal earlier (increasingFilteredIDs test rest later)

private
0 retainSelectedID : (test : Nat -> Bool) -> (word : List Nat) -> {id : Nat} ->
  Elem id word -> test id = True -> Elem id (filter test word)
retainSelectedID test (head :: rest) Here selected = rewrite selected in Here
retainSelectedID test (head :: rest) (There next) selected with (test head)
  retainSelectedID test (head :: rest) (There next) selected | False = retainSelectedID test rest next selected
  retainSelectedID test (head :: rest) (There next) selected | True = There (retainSelectedID test rest next selected)

||| An increasing class projection forbids any backwards ID order inside
||| that class, even if other classes are physically interleaved.
export
0 increasingClassRejectsLate : (test : Nat -> Bool) -> (word : List Nat) -> {floor : Nat} ->
  ByOrdinal id floor (filter test word) -> {i, j : Nat} ->
  (atI : Elem i word) -> (atJ : Elem j word) -> test i = True -> test j = True ->
  LTE (memberIndex atJ) (memberIndex atI) -> Not (LT i j)
increasingClassRejectsLate test (head :: tail) ordered Here Here _ _ _ reversed = succNotLTEpred reversed
increasingClassRejectsLate test (head :: tail) ordered Here (There later) _ _ offset order = succNotLTEzero offset
increasingClassRejectsLate test (head :: tail) {floor} ordered (There next) Here keepI keepJ _ reversed =
  laterIsBigger (replace {p = ByOrdinal id floor} (include keepJ) ordered) (retainSelectedID test tail next keepI)
  where
    0 include : test head = True -> filter test (head :: tail) = head :: filter test tail
    include kept = rewrite kept in Refl
    0 laterIsBigger : ByOrdinal id floor (head :: filter test tail) -> Elem i (filter test tail) -> Void
    laterIsBigger (NextOrdinal _ afterWord) member = succNotLTEpred (transitive reversed (lteSuccLeft (ordinalBound afterWord member)))
increasingClassRejectsLate test (head :: tail) ordered (There next) (There later) keepI keepJ (LTESucc order) reversed with (test head)
  increasingClassRejectsLate test (head :: tail) ordered (There next) (There later) keepI keepJ (LTESucc order) reversed | False =
    increasingClassRejectsLate test tail ordered next later keepI keepJ order reversed
  increasingClassRejectsLate test (head :: tail) (NextOrdinal _ ordered) (There next) (There later) keepI keepJ (LTESucc order) reversed | True =
    increasingClassRejectsLate test tail ordered next later keepI keepJ order reversed

private
0 checkedAtLocation : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, end : SystemState name key value world error} ->
  {trace : Transitions first end} -> {action : Action name key value world error} ->
  (location : LocatedActionOccurrence action trace) -> AlignedTransitions name key world error value ne ke trace ->
  checkedApplyAction @{ne} @{ke} action (actionBeforeState location) = Just (transitionTag (locatedTransition location), actionAfterState location)
checkedAtLocation {name} {key} {world} {error} {value} {ne} {ke} {action} location aligned =
  atHead (locatedTransition location) (afterActionOccurrence location)
    (snd (alignedAppendSplit (beforeActionOccurrence location) (MoreTransitions (locatedTransition location) (afterActionOccurrence location))
      (replace {p = AlignedTransitions name key world error value ne ke} (sym (actionOccurrenceDecomposition location)) aligned))) (locatedAction location)
  where
    0 atHead : {before, cut, end : SystemState name key value world error} ->
      (step : Transition before cut) -> (rest : Transitions cut end) ->
      AlignedTransitions name key world error value ne ke (MoreTransitions step rest) -> transitionAction step = action ->
      checkedApplyAction @{ne} @{ke} action before = Just (transitionTag step, cut)
    atHead {before} {cut} _ _ (AlignedStep observed tag checked _ _) exact =
      replace {p = \a => checkedApplyAction @{ne} @{ke} a before = Just (tag, cut)} exact checked

private
0 locateScopeBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {actor : name} -> {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  FirstScopeBirth ne actor trace ->
  (parent : Parent name ** component : Component key value world error **
    hit : LocatedActionOccurrence (OInsert actor parent component) trace ** LT (locatedActionOrdinal hit) (transitionCount trace))
locateScopeBirth (ScopeBirthHere step rest absent parent component label) =
  (parent ** component ** MkLocatedActionOccurrence _ _ NoTransitions step rest label Refl ** LTESucc LTEZero)
locateScopeBirth (ScopeBirthLater step rest absent later) = case locateScopeBirth later of
  (parent ** component ** MkLocatedActionOccurrence before afterState history picked suffix label exact ** ordered) =>
    (parent ** component ** MkLocatedActionOccurrence before afterState (MoreTransitions step history) picked suffix label (cong (MoreTransitions step) exact) ** LTESucc ordered)

private
0 locatedCutRewrite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> {earlier, later : Transitions first end} ->
  {action : Action name key value world error} -> (same : earlier = later) -> (found : LocatedActionOccurrence action earlier) ->
  locatedActionOrdinal (replace {p = LocatedActionOccurrence action} same found) = locatedActionOrdinal found
locatedCutRewrite Refl found = Refl

||| For a checked source from an empty registry with unique raw births,
||| every native scope guard orders that owner's exact insertion before the
||| guarded occurrence, including the scope guard of a child insertion.
export
0 nativeScopeOrdinals : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {first, end : SystemState name key value world error} ->
  (trace : Transitions first end) -> AlignedTransitions name key world error value ne ke trace ->
  bindings (registry first) = [] -> UniqueRawNameInsertions name key world error value ne ke trace ->
  (actor : name) -> {parent : Parent name} -> {component : Component key value world error} ->
  {action : Action name key value world error} ->
  (birth : LocatedActionOccurrence (OInsert actor parent component) trace) ->
  (use : LocatedActionOccurrence action trace) -> RequiresResident actor action -> LT (locatedActionOrdinal birth) (locatedActionOrdinal use)
nativeScopeOrdinals {name} {key} {world} {error} {value} ne ke {first} trace aligned empty unique actor {parent} {component} {action} birth use needs =
  case locateScopeBirth (scopeBirthBeforeUse ne ke actor (beforeActionOccurrence use) (alignedBeforePhysicalHit use aligned)
    (lookupFiberEmptyRegistry ne actor first empty) action (transitionTag (locatedTransition use)) needs (checkedAtLocation use aligned)) of
    (p ** c ** earlier ** ordered) => finish p c
      (beforeCutOccurrence name key world error value (beforeActionOccurrence use)
        (MoreTransitions (locatedTransition use) (afterActionOccurrence use)) (OInsert actor p c) earlier)
      (replace {p = \index => LT index (locatedActionOrdinal use)}
        (sym (beforeCutOccurrenceOrdinal name key world error value (beforeActionOccurrence use)
          (MoreTransitions (locatedTransition use) (afterActionOccurrence use)) (OInsert actor p c) earlier)) ordered)
  where
    0 finish : (p : Parent name) -> (c : Component key value world error) ->
      (previous : LocatedActionOccurrence (OInsert actor p c) (appendTransitions (beforeActionOccurrence use)
        (MoreTransitions (locatedTransition use) (afterActionOccurrence use)))) ->
      LT (locatedActionOrdinal previous) (locatedActionOrdinal use) -> LT (locatedActionOrdinal birth) (locatedActionOrdinal use)
    finish p c previous ordered = replace {p = \index => LT index (locatedActionOrdinal use)}
      (trans (sym (locatedCutRewrite (actionOccurrenceDecomposition use) previous))
        (uniqueInsertionPosition unique actor p parent c component
          (replace {p = LocatedActionOccurrence (OInsert actor p c)} (actionOccurrenceDecomposition use) previous) birth)) ordered
