module DGamma.CP5ReachedProjectionDeck

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalCatalogueDecode
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalPhysicalClasses
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalReducedCatalogue
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Nat
import Data.Nat.Order.Properties
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a genuine precedence in the witnessed source word is used as a
||| static edge. Native replay separately checks availability, scope, child
||| licences and cursor guards on every candidate cut.
public export
0 reachedSlotEdge :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> List (GuardSlot name key world error value) -> Nat -> Nat -> Bool
reachedSlotEdge ne slots i j = lt i j && guardRosterEdge ne slots i j

0 numberedLower : (start, count : Nat) -> {n : Nat} -> Elem n (numberSlots start count) -> LTE start n
numberedLower start Z none = void (uninhabited none)
numberedLower start (S n) Here = reflexive
numberedLower start (S n) (There later) = lteSuccLeft (numberedLower (S start) n later)

export
0 reachedDeckChronology :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (slots : List (GuardSlot name key world error value)) -> (start, count : Nat) ->
  Chronology (reachedSlotEdge ne slots) (numberSlots start count)
reachedDeckChronology ne slots start Z = ChronologyEnd
reachedDeckChronology ne slots start (S n) = ChronologyStep ready (reachedDeckChronology ne slots (S start) n)
  where
    0 ready : ReadyIn (reachedSlotEdge ne slots) (numberSlots start (S n)) start
    ready earlier member = rewrite notLteIsnotlte (S earlier) start
      (\lt => succNotLTEpred (transitive lt (numberedLower start (S n) member))) in Refl

export
0 reflexiveRoster : (ids : List Nat) -> Reorders ids ids
reflexiveRoster [] = EmptyReorder
reflexiveRoster (_ :: rest) = InsertReorder (reflexiveRoster rest) OccurrenceFirst

export
0 reachedDeckLabels :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  map (slotLabel first rest) (numberSlots 0 (length (first :: rest))) = map slotAction (first :: rest)
reachedDeckLabels {name} {key} {world} {error} {value} first rest = trans
  (sym (mapFusion Builtin.snd (classedID first rest) (numberSlots 0 (length (first :: rest)))))
  (trans (cong (map Builtin.snd) (classedIDsReadRoster first rest))
    (mapFusion Builtin.snd (classedSlot {name} {key} {world} {error} {value}) (first :: rest)))

0 noRecoveryFromCursorSafe :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (action : Action name key value world error) -> (tag : RuleTag) -> cursorSafeLabel action tag = True -> noRecoveryLabel action tag = True
noRecoveryFromCursorSafe (LUnload _) _ Refl impossible
noRecoveryFromCursorSafe (LBegin _) _ safe = safe
noRecoveryFromCursorSafe (LAdvance _) _ safe = safe
noRecoveryFromCursorSafe (LDivert _) _ safe = safe
noRecoveryFromCursorSafe (LLeave _) _ safe = safe
noRecoveryFromCursorSafe (OInsert _ _ _) _ safe = safe
noRecoveryFromCursorSafe (ORetire _) _ safe = safe
noRecoveryFromCursorSafe (ORemove _) _ safe = safe

export
0 reachedWordNeverRecovers :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {start, end : SystemState name key value world error} ->
  {trace : Transitions start end} -> {actions : List (Action name key value world error)} ->
  (word : CanonicalWord ne ke actions trace) -> cursorWordSafe word = True -> wordNeverRecovers word = True
reachedWordNeverRecovers WordEnd _ = Refl
reachedWordNeverRecovers (WordStep action tag checked rest next) safe =
  rewrite noRecoveryFromCursorSafe action tag (boolAndLeft _ _ safe) in reachedWordNeverRecovers next (boolAndRight _ _ safe)
