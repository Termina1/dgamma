module DGamma.CP5O19OneSidedColumnsSpike

import DGamma.Core
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19OneSidedRootRowSpike
import DGamma.CP5O19ExpandedWholeSpike
import DGamma.CP5O19WholeBlockSpike
import DGamma.CP5O19OriginalBlockClassSpike
import Data.List.Elem
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19CartesianNumericSpike
import DGamma.CP5O19CartesianWordRowSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19CartesianInsertionSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19MixedRowDispatcherSpike
import DGamma.CP5O19PairObservationSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ExpandedControlRowSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

public export
record O19OneSidedBand
  (name, key, world, error : Type) (value : key -> Type) (leftActor, rightActor : name)
  {first, before, last : SystemState name key value world error}
  (source : Transitions first last) (earlier : Transitions first before)
  (leftWord, rightWord, suffixWord : List (Action name key value world error)) where
  constructor MkO19OneSidedBand
  oneBandRightBefore : SystemState name key value world error
  oneBandRightAfter : SystemState name key value world error
  oneBandLeft : Transitions before oneBandRightBefore
  oneBandRight : Transitions oneBandRightBefore oneBandRightAfter
  oneBandSuffix : Transitions oneBandRightAfter last
  0 oneBandExact : appendTransitions earlier (appendTransitions oneBandLeft (appendTransitions oneBandRight oneBandSuffix)) = source
  0 oneBandLeftWord : o19ActionWord oneBandLeft = leftWord
  0 oneBandRightWord : o19ActionWord oneBandRight = rightWord
  0 oneBandSuffixWord : o19ActionWord oneBandSuffix = suffixWord
  0 oneBandLeftClass : O19LocalLabels (O19OwnedPaperLabel leftActor) oneBandLeft
  0 oneBandRightClass : O19LocalLabels (O19OneSidedRightLabel leftActor rightActor) oneBandRight

export
0 o19BandAfterOneSidedRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, sourceLast, before, rightBefore, rightAfter, end : SystemState name key value world error} ->
  (leftOwner, rightOwner : name) ->
  (source : Transitions first sourceLast) -> (earlier : Transitions first before) ->
  (left : Transitions before rightBefore) -> (right : Transition rightBefore rightAfter) ->
  (restRight : Transitions rightAfter end) -> (suffix : Transitions end sourceLast) ->
  (exact : appendTransitions earlier (appendTransitions left (MoreTransitions right (appendTransitions restRight suffix))) = source) ->
  (leftWord, remaining, suffixWord : List (Action name key value world error)) ->
  (leftExact : o19ActionWord left = leftWord) -> (rightExact : o19ActionWord restRight = remaining) -> (suffixExact : o19ActionWord suffix = suffixWord) ->
  O19LocalLabels (O19OwnedPaperLabel leftOwner) left -> O19LocalLabels (O19OneSidedRightLabel leftOwner rightOwner) restRight ->
  (row : O19ExpandedRow name key world error value protocol nameEq keyEq source earlier left right (appendTransitions restRight suffix)) ->
  O19OneSidedBand name key world error value leftOwner rightOwner
    (cursorTrace (mixedRowCursor (wordRow (expandedRow row))))
    (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions))
    leftWord remaining suffixWord
o19BandAfterOneSidedRow leftOwner rightOwner source earlier left right restRight suffix exact
  leftWord remaining suffixWord leftExact rightExact suffixExact leftClass rightClass row =
  cutRemaining (o19CutByWord leftWord (remaining ++ suffixWord) (mixedRowRest (wordRow (expandedRow row)))
    (trans (wordRowRest (expandedRow row))
      (cong2 (++) leftExact (trans (o19ActionWordAppend restRight suffix) (cong2 (++) rightExact suffixExact)))))
  where
    0 cutRemaining :
      (leftCut : O19WordCut name key world error value leftWord (remaining ++ suffixWord) (mixedRowRest (wordRow (expandedRow row)))) ->
      O19OneSidedBand name key world error value leftOwner rightOwner
        (cursorTrace (mixedRowCursor (wordRow (expandedRow row))))
        (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions)) leftWord remaining suffixWord
    cutRemaining leftCut = assemble (o19CutByWord remaining suffixWord (cutSuffix leftCut) (cutRightWord leftCut))
      where
        0 assemble : (rightCut : O19WordCut name key world error value remaining suffixWord (cutSuffix leftCut)) ->
          O19OneSidedBand name key world error value leftOwner rightOwner
            (cursorTrace (mixedRowCursor (wordRow (expandedRow row))))
            (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions)) leftWord remaining suffixWord
        assemble rightCut = MkO19OneSidedBand (cutMiddle leftCut) (cutMiddle rightCut) (cutPrefix leftCut) (cutPrefix rightCut) (cutSuffix rightCut)
          assembledExact (cutLeftWord leftCut) (cutLeftWord rightCut) (cutRightWord rightCut)
          (o19RelativeClasses (O19OwnedPaperLabel leftOwner) (cursorDerivation (mixedRowCursor (wordRow (expandedRow row))))
            earlier left (MoreTransitions right (appendTransitions restRight suffix))
            (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions))
            (cutPrefix leftCut) (appendTransitions (cutPrefix rightCut) (cutSuffix rightCut)) exact assembledExact leftCount
            (\index, bound => trans (cong2 o19SitesPull (expandedRowSites row)
              (trans (cong (+ index) (transitionPrefixLength earlier (mixedRowRight (wordRow (expandedRow row)))))
                (plusSuccRightSucc (transitionCount earlier) index)))
              (trans (o19RowSitesPull (transitionCount earlier) (transitionCount left) (transitionCount earlier + S index))
                (o19RowPullInside (transitionCount earlier) (transitionCount left) index (replace {p = LT index} leftCount bound)))) leftClass)
          (o19RelativeClasses (O19OneSidedRightLabel leftOwner rightOwner) (cursorDerivation (mixedRowCursor (wordRow (expandedRow row))))
            (appendTransitions earlier (appendTransitions left (MoreTransitions right NoTransitions))) restRight suffix
            (appendTransitions (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions)) (cutPrefix leftCut))
            (cutPrefix rightCut) (cutSuffix rightCut)
            (trans (o19PrefixThroughRightHead earlier left right restRight suffix) exact)
            (trans (appendTransitionsAssociative (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions))
              (cutPrefix leftCut) (appendTransitions (cutPrefix rightCut) (cutSuffix rightCut))) assembledExact)
            (trans (cutLeftCount rightCut) (trans (sym (cong length rightExact)) (o19ActionWordLength restRight)))
            (\index, bound => trans (cong2 o19SitesPull (expandedRowSites row) (cong (+ index) reachedRightCount))
              (trans (o19RowSitesPull (transitionCount earlier) (transitionCount left) ((transitionCount earlier + S (transitionCount left)) + index))
                (trans (o19RowPullBeyond (transitionCount earlier) (transitionCount left) index)
                  (cong (+ index) (sym (o19PrefixThroughRightCount earlier left right)))))) rightClass)
          where
            0 leftCount : transitionCount (cutPrefix leftCut) = transitionCount left
            leftCount = trans (cutLeftCount leftCut) (trans (sym (cong length leftExact)) (o19ActionWordLength left))
            0 reachedRightCount : transitionCount (appendTransitions
              (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions)) (cutPrefix leftCut)) =
              transitionCount earlier + S (transitionCount left)
            reachedRightCount = trans (o19TransitionCountAppend
                (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions)) (cutPrefix leftCut))
              (trans (cong2 (+) (transitionPrefixLength earlier (mixedRowRight (wordRow (expandedRow row)))) leftCount)
                (plusSuccRightSucc (transitionCount earlier) (transitionCount left)))
            0 assembledExact : appendTransitions (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions))
              (appendTransitions (cutPrefix leftCut) (appendTransitions (cutPrefix rightCut) (cutSuffix rightCut))) =
                cursorTrace (mixedRowCursor (wordRow (expandedRow row)))
            assembledExact = trans
              (cong (appendTransitions (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions)))
                (trans (cong (appendTransitions (cutPrefix leftCut)) (cutDecomposition rightCut)) (cutDecomposition leftCut)))
              (trans (appendTransitionsAssociative earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions)
                (mixedRowRest (wordRow (expandedRow row)))) (mixedRowDecomposition (wordRow (expandedRow row))))

export
0 o19OneSidedColumnInduction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, originalLast, before : SystemState name key value world error} ->
  (original : Transitions first originalLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder original) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq original) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap original blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq original) ->
  (current : O19ReachedCursor name key world error value protocol nameEq keyEq original) ->
  (earlier : Transitions first before) -> (leftWord, remaining, suffixWord : List (Action name key value world error)) ->
  O19OneSidedBand name key world error value (actorLeft swap) (actorRight swap) (cursorTrace current) earlier leftWord remaining suffixWord ->
  O19ExpandedColumns name key world error value protocol nameEq keyEq (cursorTrace current) earlier leftWord remaining suffixWord
o19OneSidedColumnInduction {before} nameEq keyEq protocol swap original blocks bundle safety unique current earlier leftWord [] suffixWord
  (MkO19OneSidedBand _ _ left NoTransitions suffix exact leftExact rightExact suffixExact leftClass rightClass) =
  MkO19ExpandedColumns
    (MkO19ColumnRun (MkO19ReachedCursor (cursorFinal current) (cursorTrace current) (cursorBundle current) (cursorUnique current) FiniteAdjacentSwapDone)
      before NoTransitions (appendTransitions left suffix) exact Refl
      (trans (o19ActionWordAppend left suffix) (cong2 (++) leftExact suffixExact))
      (sym (multZeroRightZero (length leftWord)))) Refl
o19OneSidedColumnInduction nameEq keyEq protocol swap original blocks bundle safety unique current earlier leftWord [] suffixWord
  (MkO19OneSidedBand _ _ left (MoreTransitions right rest) suffix exact leftExact rightExact suffixExact leftClass rightClass) =
  void (uninhabited (cong length rightExact))
o19OneSidedColumnInduction nameEq keyEq protocol swap original blocks bundle safety unique current earlier leftWord (head :: remaining) suffixWord
  (MkO19OneSidedBand _ _ left NoTransitions suffix exact leftExact rightExact suffixExact leftClass rightClass) =
  void (uninhabited (cong length rightExact))
o19OneSidedColumnInduction nameEq keyEq protocol swap original blocks bundle safety unique current earlier leftWord (head :: remaining) suffixWord
  (MkO19OneSidedBand _ _ left (MoreTransitions right rest) suffix exact leftExact rightExact suffixExact leftClass rightClass) =
  afterRow (o19DispatchOneSidedRow nameEq keyEq protocol swap original blocks bundle safety unique current earlier left right (appendTransitions rest suffix)
    exact (o19OwnedActivationsFromLabels (actorLeft swap) left leftClass) (transitionAction right) (transitionTag right) Refl Refl
    (rightClass (MkLocatedActionOccurrence _ _ NoTransitions right rest Refl Refl)))
  where
    0 remainingClass : O19LocalLabels (O19OneSidedRightLabel (actorLeft swap) (actorRight swap)) rest
    remainingClass (MkLocatedActionOccurrence localBefore localAfter localPrefix step localSuffix labelled split) =
      rightClass (MkLocatedActionOccurrence localBefore localAfter (MoreTransitions right localPrefix) step localSuffix labelled (cong (MoreTransitions right) split))
    0 afterRow : (row : O19ExpandedRow name key world error value protocol nameEq keyEq (cursorTrace current) earlier left right (appendTransitions rest suffix)) ->
      O19ExpandedColumns name key world error value protocol nameEq keyEq (cursorTrace current) earlier leftWord (head :: remaining) suffixWord
    afterRow row = o19ExpandedColumnsCons (cursorTrace current) earlier left right (appendTransitions rest suffix) leftWord head remaining suffixWord row
      (trans (sym (o19ActionWordLength left)) (cong length leftExact)) (fst (consInjective rightExact))
      (o19OneSidedColumnInduction nameEq keyEq protocol swap original blocks bundle safety unique
        (MkO19ReachedCursor (cursorFinal (mixedRowCursor (wordRow (expandedRow row)))) (cursorTrace (mixedRowCursor (wordRow (expandedRow row))))
          (cursorBundle (mixedRowCursor (wordRow (expandedRow row)))) (cursorUnique (mixedRowCursor (wordRow (expandedRow row))))
          (o19AppendFinite (cursorDerivation current) (cursorDerivation (mixedRowCursor (wordRow (expandedRow row))))))
        (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions)) leftWord remaining suffixWord
        (o19BandAfterOneSidedRow (actorLeft swap) (actorRight swap) (cursorTrace current) earlier left right rest suffix exact
          leftWord remaining suffixWord leftExact (snd (consInjective rightExact)) suffixExact leftClass remainingClass row))

export
0 o19OneSidedAdjacency :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast, before, leftEnd, rightBefore, rightEnd : SystemState name key value world error} ->
  (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (earlier : Transitions first before) -> (left : Transitions before leftEnd) ->
  (gap : Transitions leftEnd rightBefore) -> (right : Transitions rightBefore rightEnd) -> (later : Transitions rightEnd sourceLast) ->
  (appendTransitions earlier (appendTransitions left (appendTransitions gap (appendTransitions right later))) = source) ->
  transitionCount gap = 0 ->
  O19LocalLabels (O19OwnedPaperLabel (actorLeft swap)) left ->
  O19LocalLabels (O19OneSidedRightLabel (actorLeft swap) (actorRight swap)) right ->
  O19ExpandedColumns name key world error value protocol nameEq keyEq source earlier (o19ActionWord left) (o19ActionWord right) (o19ActionWord later)
o19OneSidedAdjacency {leftEnd} {rightEnd} nameEq keyEq protocol swap source blocks bundle safety unique earlier left NoTransitions right later exact adjacent leftClass rightClass =
  o19OneSidedColumnInduction nameEq keyEq protocol swap source blocks bundle safety unique
    (o19InitialCursor nameEq keyEq protocol source bundle unique) earlier
    (o19ActionWord left) (o19ActionWord right) (o19ActionWord later)
    (MkO19OneSidedBand leftEnd rightEnd left right later exact Refl Refl Refl leftClass rightClass)
o19OneSidedAdjacency nameEq keyEq protocol swap source blocks bundle safety unique earlier left (MoreTransitions step rest) right later exact adjacent leftClass rightClass =
  void (uninhabited adjacent)

||| Convert an exact native occurrence (located by its cut rather than by a
||| search for its action) to the row classifier interface.
export
0 o19OneSidedNativeLabels :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (label : Action name key value world error -> RuleTag -> Type) ->
  ({a, b : SystemState name key value world error} -> (step : Transition a b) -> OccursIn step trace ->
    label (transitionAction step) (transitionTag step)) -> O19LocalLabels label trace
o19OneSidedNativeLabels label inspect occurrence =
  replace {p = \action => label action (transitionTag (locatedTransition occurrence))} (locatedAction occurrence)
    (inspect (locatedTransition occurrence) (o19LocatedMember occurrence))

||| Dispatch membership in a physical append without reducing it to
||| equality of action values.
export
0 o19OneSidedNativeAppend :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, last : SystemState name key value world error} ->
  (label : Action name key value world error -> RuleTag -> Type) ->
  (left : Transitions first middle) -> (right : Transitions middle last) ->
  ({a, b : SystemState name key value world error} -> (step : Transition a b) -> OccursIn step left ->
    label (transitionAction step) (transitionTag step)) ->
  ({a, b : SystemState name key value world error} -> (step : Transition a b) -> OccursIn step right ->
    label (transitionAction step) (transitionTag step)) ->
  {a, b : SystemState name key value world error} -> (step : Transition a b) -> OccursIn step (appendTransitions left right) ->
  label (transitionAction step) (transitionTag step)
o19OneSidedNativeAppend label NoTransitions right inspectLeft inspectRight step member = inspectRight step member
o19OneSidedNativeAppend label (MoreTransitions head rest) right inspectLeft inspectRight _ OccursHere = inspectLeft head OccursHere
o19OneSidedNativeAppend label (MoreTransitions head rest) right inspectLeft inspectRight step (OccursLater member) =
  o19OneSidedNativeAppend label rest right (\edge, there => inspectLeft edge (OccursLater there)) inspectRight step member

||| The forcing grammar owns every root head and associates each control with
||| an earlier native insertion. Start with no known roots. The accumulator
||| receives its exclusions only at actual inserted heads.
export
0 o19ForcedNativeRightLabel :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (leftOwner, rightOwner : name) ->
  {coreStart, coreEnd, first, last : SystemState name key value world error} ->
  {core : Transitions coreStart coreEnd} -> {roots : List name} ->
  (bundle : Transitions first last) -> OrderedForcedRootBundle nameEq rightOwner core roots bundle ->
  AlignedTransitions name key world error value nameEq keyEq bundle ->
  ({a, b : SystemState name key value world error} -> (birth : Transition a b) -> OccursIn birth bundle ->
    (root : name) -> (component : Component key value world error) ->
    transitionAction birth = OInsert root Root component -> Not (root = leftOwner)) ->
  ((root : name) -> Elem root roots -> Not (root = leftOwner)) ->
  {a, b : SystemState name key value world error} -> (step : Transition a b) -> OccursIn step bundle ->
  O19OneSidedRightLabel leftOwner rightOwner (transitionAction step) (transitionTag step)
o19ForcedNativeRightLabel nameEq keyEq leftOwner rightOwner _ ForcedBundleEnd aligned birth known step member impossible
o19ForcedNativeRightLabel nameEq keyEq leftOwner rightOwner _ (ForcedBundleInsert root component edge rest inserted reason tail)
  aligned birth known _ OccursHere =
    replace {p = \action => O19OneSidedRightLabel leftOwner rightOwner action (transitionTag edge)} (sym inserted)
      (replace {p = O19OneSidedRightLabel leftOwner rightOwner (OInsert root Root component)}
        (sym (o19AlignedOriginalInsertTag nameEq keyEq root Root component _ _ edge
          (fst (alignedAppendSplit (MoreTransitions edge NoTransitions) rest aligned)) inserted))
        (OneSidedRootInsert root component (birth edge OccursHere root component inserted)))
o19ForcedNativeRightLabel nameEq keyEq leftOwner rightOwner _ (ForcedBundleInsert root component edge rest inserted reason tail)
  aligned birth known step (OccursLater member) =
    o19ForcedNativeRightLabel nameEq keyEq leftOwner rightOwner rest tail
      (snd (alignedAppendSplit (MoreTransitions edge NoTransitions) rest aligned))
      (\first, there => birth first (OccursLater there))
      (\wanted, within => case within of
        Here => birth edge OccursHere root component inserted
        There prior => known wanted prior) step member
o19ForcedNativeRightLabel nameEq keyEq leftOwner rightOwner _ (ForcedBundleRetire root fiber edge rest prior found parent controlled tail)
  aligned birth known _ OccursHere =
    replace {p = \action => O19OneSidedRightLabel leftOwner rightOwner action (transitionTag edge)} (sym controlled)
      (OneSidedOrdinary (ExpandedControlLabel root LocalRetire (known root prior)))
o19ForcedNativeRightLabel nameEq keyEq leftOwner rightOwner _ (ForcedBundleRemove root fiber edge rest prior found parent controlled tail)
  aligned birth known _ OccursHere =
    replace {p = \action => O19OneSidedRightLabel leftOwner rightOwner action (transitionTag edge)} (sym controlled)
      (OneSidedOrdinary (ExpandedControlLabel root LocalRemove (known root prior)))
o19ForcedNativeRightLabel nameEq keyEq leftOwner rightOwner _ (ForcedBundleRetire root fiber edge rest prior found parent controlled tail)
  aligned birth known step (OccursLater member) =
    o19ForcedNativeRightLabel nameEq keyEq leftOwner rightOwner rest tail
      (snd (alignedAppendSplit (MoreTransitions edge NoTransitions) rest aligned))
      (\first, there => birth first (OccursLater there)) known step member
o19ForcedNativeRightLabel nameEq keyEq leftOwner rightOwner _ (ForcedBundleRemove root fiber edge rest prior found parent controlled tail)
  aligned birth known step (OccursLater member) =
    o19ForcedNativeRightLabel nameEq keyEq leftOwner rightOwner rest tail
      (snd (alignedAppendSplit (MoreTransitions edge NoTransitions) rest aligned))
      (\first, there => birth first (OccursLater there)) known step member

||| The original right production split, including its independently
||| observable core labels. No reached data is part of this restricted input.
public export
record O19SelectedAttachedBody
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (owner, leftOwner : name)
  {first, last : SystemState name key value world error} (body : Transitions first last) where
  constructor MkO19SelectedAttachedBody
  attachedCoreEnd : SystemState name key value world error
  attachedCore : Transitions first attachedCoreEnd
  attachedTail : Transitions attachedCoreEnd last
  0 attachedCutExact : appendTransitions attachedCore attachedTail = body
  0 attachedSourceCore : ActorLifecycleCore nameEq owner attachedCore
  0 attachedSourceTail : OrderedForcedRootBundle nameEq owner attachedCore [] attachedTail
  0 attachedCoreLabels : O19LocalLabels (O19ExpandedRightLabel leftOwner owner) attachedCore

||| Observe the selected attached block on its original native range.
||| Root inserts and both controls come from the stated original grammar;
||| no distinctness or right-tail label oracle is required from the caller.
export
0 o19SelectedAttachedLabels :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  O19SelectedAttachedBody name key world error value nameEq (actorRight swap) (actorLeft swap)
    (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  O19LocalLabels (O19OneSidedRightLabel (actorLeft swap) (actorRight swap))
    (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
o19SelectedAttachedLabels nameEq keyEq protocol swap source blocks bundle safety unique attached =
  observe (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) Refl attached
  where
    0 label : Action name key value world error -> RuleTag -> Type
    label = O19OneSidedRightLabel (actorLeft swap) (actorRight swap)
    0 observe :
      (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source) ->
      block = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety) ->
      O19SelectedAttachedBody name key world error value nameEq (actorRight swap) (actorLeft swap) (blockBody block) ->
      O19LocalLabels label (actorBlockTrace block)
    observe block same (MkO19SelectedAttachedBody _ core roots cut coreGrammar rootGrammar coreLabels) =
      o19OneSidedNativeLabels label inspect
      where
        0 bodyAligned : AlignedTransitions name key world error value nameEq keyEq (blockBody block)
        bodyAligned = fst (alignedAppendSplit (blockBody block) (traceAfterBlock block)
          (snd (alignedAppendSplit (prefixToBlockOpening block) (appendTransitions (blockBody block) (traceAfterBlock block))
            (replace {p = AlignedTransitions name key world error value nameEq keyEq}
              (sym (trans (appendTransitionsAssociative (traceBeforeBlock block)
                (MoreTransitions (beginTransition (blockOpening block)) NoTransitions)
                (appendTransitions (blockBody block) (traceAfterBlock block))) (blockDecomposition block))) (replayAligned bundle)))))
        0 embedRight : {start, middle, end, a, b : SystemState name key value world error} ->
          (prior : Transitions start middle) -> (tail : Transitions middle end) ->
          (step : Transition a b) -> OccursIn step tail -> OccursIn step (appendTransitions prior tail)
        embedRight NoTransitions tail step there = there
        embedRight (MoreTransitions edge rest) tail step there = OccursLater (embedRight rest tail step there)
        0 inspectBody : {a, b : SystemState name key value world error} -> (step : Transition a b) ->
          OccursIn step (appendTransitions core roots) -> label (transitionAction step) (transitionTag step)
        inspectBody = o19OneSidedNativeAppend label core roots
          (\step, member => case o19LocatedNativeTag core step member of
            (loc ** tag) => OneSidedOrdinary (replace {p = O19ExpandedRightLabel (actorLeft swap) (actorRight swap) (transitionAction step)} tag (coreLabels loc)))
          (o19ForcedNativeRightLabel nameEq keyEq (actorLeft swap) (actorRight swap) roots rootGrammar
            (snd (alignedAppendSplit core roots (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym cut) bodyAligned)))
            (\edge, member, root, component, inserted => o19SanctionedRightBirthDistinctFromLeft nameEq keyEq protocol
              swap source blocks bundle safety unique edge
              (replace {p = \ep => OccursIn edge (blockBody ep)} same
                (replace {p = OccursIn edge} cut (embedRight core roots edge member))) root Root component inserted)
            (\root, absent => case absent of _ impossible))
        0 inspect : {a, b : SystemState name key value world error} -> (step : Transition a b) ->
          OccursIn step (actorBlockTrace block) -> label (transitionAction step) (transitionTag step)
        inspect _ OccursHere = OneSidedOrdinary (ExpandedPaperLabel OwnedBeginLabel)
        inspect step (OccursLater member) = inspectBody step (replace {p = OccursIn step} (sym cut) member)

export
0 o19OneSidedSelectedColumns :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  O19LocalLabels (O19OwnedPaperLabel (actorLeft swap)) (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) ->
  O19SelectedAttachedBody name key world error value nameEq (actorRight swap) (actorLeft swap)
    (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  O19ExpandedColumns name key world error value protocol nameEq keyEq source
    (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
    (o19ActionWord (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
    (o19ActionWord (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))
    (o19ActionWord (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))
o19OneSidedSelectedColumns nameEq keyEq protocol swap source blocks bundle safety unique leftClass attached =
  o19OneSidedAdjacency nameEq keyEq protocol swap source blocks bundle safety unique
    (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
    (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
    (betweenBlocks (safetyBlocksOrdered safety))
    (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
    (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
    (o19ActualBlockSpines (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
      (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (safetyBlocksOrdered safety))
    (safetyBlocksAdjacent safety) leftClass (o19SelectedAttachedLabels nameEq keyEq protocol swap source blocks bundle safety unique attached)

export
0 o19WholeFromOneSidedAttached :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  O19LocalLabels (O19OwnedPaperLabel (actorLeft swap)) (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) ->
  O19SelectedAttachedBody name key world error value nameEq (actorRight swap) (actorLeft swap)
    (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  O19WholeBlockUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique
o19WholeFromOneSidedAttached nameEq keyEq protocol swap source blocks bundle safety unique leftClass attached =
  o19WholeFromExpandedSelectedColumns nameEq keyEq protocol swap source blocks bundle safety unique
    (o19OneSidedSelectedColumns nameEq keyEq protocol swap source blocks bundle safety unique leftClass attached)
