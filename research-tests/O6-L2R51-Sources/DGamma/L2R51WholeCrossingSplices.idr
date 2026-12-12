module DGamma.L2R51WholeCrossingSplices

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R50SiblingContinuation
import DGamma.L2R51RouteCrossing

%default total
%unbound_implicits off

||| The two whole literal splits of the R50 prepared family around a
||| real removal diamond. No sealed suffix or recursive bundle is claimed.
public export
record PreparedCrossingSplices {0 leftCut, rightCut : SystemState Nat Bool (\key => Unit) Unit String}
  {0 leftRoute : Transitions (siblingState 10) leftCut} {0 rightRoute : Transitions (siblingState 10) rightCut}
  (0 pair : LocatedReleaseCrossing Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 1 2 leftRoute rightRoute)
  (0 left : SiblingLives leftCut) (0 right : SiblingLives rightCut) where
  constructor MkPreparedCrossingSplices
  0 originalFullTail : Transitions (originalAfterPair pair) (afterFive left)
  0 returnedFullTail : Transitions (swappedFinal (removalDiamond pair)) (afterFive right)
  0 originalWholeSplit : extendSiblingBase (appendTransitions siblingPrefix leftRoute) left =
    appendTransitions siblingPrefix (MoreTransitions (firstRemove pair) (MoreTransitions (secondRemove pair) originalFullTail))
  0 returnedWholeSplit : extendSiblingBase (appendTransitions siblingPrefix rightRoute) right =
    appendTransitions siblingPrefix (MoreTransitions (movedRight (removalDiamond pair)) (MoreTransitions (movedLeft (removalDiamond pair)) returnedFullTail))

||| Append all three genuine native lives to both original root tails.
||| Use literal associativity over the checked prefix and edges; do not
||| identify independently named tapes with a state-only observation.
export
0 framePreparedCrossingSplices : {0 leftCut, rightCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 leftRoute : Transitions (siblingState 10) leftCut} -> {0 rightRoute : Transitions (siblingState 10) rightCut} ->
  (pair : LocatedReleaseCrossing Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 1 2 leftRoute rightRoute) ->
  (left : SiblingLives leftCut) -> (right : SiblingLives rightCut) -> PreparedCrossingSplices pair left right
framePreparedCrossingSplices {leftRoute} {rightRoute} pair left right = MkPreparedCrossingSplices
  (appendLives (rootsAfterOriginal pair) left) (appendLives (rootsAfterReturned pair) right)
  (trans (cong (\segment => extendSiblingBase (appendTransitions siblingPrefix segment) left) (originalReleaseSplit pair))
    (moveCommon siblingPrefix (MoreTransitions (firstRemove pair) (MoreTransitions (secondRemove pair) (rootsAfterOriginal pair))) left))
  (trans (cong (\segment => extendSiblingBase (appendTransitions siblingPrefix segment) right) (returnedReleaseSplit pair))
    (moveCommon siblingPrefix (MoreTransitions (movedRight (removalDiamond pair)) (MoreTransitions (movedLeft (removalDiamond pair)) (rootsAfterReturned pair))) right))
  where
    0 appendLives : {0 start, cut : SystemState Nat Bool (\key => Unit) Unit String} ->
      (past : Transitions start cut) -> (lives : SiblingLives cut) -> Transitions start (afterFive lives)
    appendLives past lives = appendTransitions
      (appendTransitions (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childLife lives)))
        (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fourLife lives)))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fiveLife lives))
    0 moveCommon : {0 x, y : SystemState Nat Bool (\key => Unit) Unit String} ->
      (common : Transitions (siblingState 0) x) -> (segment : Transitions x y) -> (lives : SiblingLives y) ->
      extendSiblingBase (appendTransitions common segment) lives = appendTransitions common (appendLives segment lives)
    moveCommon {y} common segment lives =
      trans (cong (\rest => appendTransitions (appendTransitions rest fourTape) fiveTape)
                   (appendTransitionsAssociative common segment childTape))
        (trans (cong (\rest => appendTransitions rest fiveTape)
          (appendTransitionsAssociative common (appendTransitions segment childTape) fourTape))
          (appendTransitionsAssociative common (appendTransitions (appendTransitions segment childTape) fourTape) fiveTape))
      where
        0 childTape : Transitions y (afterChild lives)
        childTape = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childLife lives)
        0 fourTape : Transitions (afterChild lives) (afterFour lives)
        fourTape = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fourLife lives)
        0 fiveTape : Transitions (afterFour lives) (afterFive lives)
        fiveTape = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fiveLife lives)
