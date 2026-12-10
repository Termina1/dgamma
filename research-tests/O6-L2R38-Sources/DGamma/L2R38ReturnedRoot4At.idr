module DGamma.L2R38ReturnedRoot4At

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R35ObservedOpening
import DGamma.L2R35OriginalNeutralPair
import DGamma.L2R35LeafSuffix
import DGamma.L2R36InputCursor
import DGamma.L2R36PlacedPair
import DGamma.L2R37LeafValid
import DGamma.L2R37Root4
import DGamma.L2R38ExactAppend
import DGamma.L2R38PlacementAppend
import Data.DPair
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Preserve the abstract original path index rather than using closed
||| conversions for the AB prefix in each projection. The BA path is
||| built from the returned release and Child3 lifespine in this record.
public export
record ReturnedRoot4At {0 aCut : SystemState Nat Bool (\key => Unit) Unit String}
  (0 original : Transitions (siblingState 0) aCut) where
  constructor MkReturnedRoot4At
  routeBAPriorCut : SystemState Nat Bool (\key => Unit) Unit String
  routeBAPrior : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] routeBAPriorCut
  childBAEnd : SystemState Nat Bool (\key => Unit) Unit String
  childBALife : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] routeBAPriorCut childBAEnd
  root4PriorPlacement : PlacedSiblingPair
    original
    (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace routeBAPrior))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) childBALife))
  root4Appended : PhysicalLeafAppend 4
    original
    (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace routeBAPrior))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) childBALife))
