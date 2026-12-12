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
