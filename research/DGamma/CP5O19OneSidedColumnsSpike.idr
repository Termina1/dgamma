module DGamma.CP5O19OneSidedColumnsSpike

import DGamma.Core
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19OneSidedRootRowSpike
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
