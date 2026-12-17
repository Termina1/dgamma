module DGamma.L2R38PairPlacement45

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R36PlacedPair
import DGamma.L2R38ExactAppend
import DGamma.L2R38ReturnedRoot4At
import DGamma.L2R38Root4Frame
import DGamma.L2R38PairedRoot4Frame
import DGamma.L2R38Root45Append
import DGamma.L2R38ActualRoot45
import DGamma.L2R38Root45Cells
import DGamma.L2R38PairedRoot45Cells
import DGamma.L2R38AppendPlacement
import DGamma.L2R38OriginalChildBack
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce all frozen placement fields on this exact pair, not just
||| conditional placement on some supplied post-Root5 support state.
export
0 returnedPairPlacement45 : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  (step5 : Root5OnStage (root4Appended run)) ->
  CanonicalInputPlacement Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (afterOriginalLeaf (root5InRoot45 step5)) [0,3,4,5]
    (appendTransitions (appendTransitions original
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (originalLeaf (root4Appended run))))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (originalLeaf (root5InRoot45 step5))))
    (appendTransitions (appendTransitions (priorReturnedBA run)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root4Appended run))))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root5InRoot45 step5))))
returnedPairPlacement45 run step5 = placementThroughLeafFrame
  (appendTransitions (priorReturnedBA run) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root4Appended run))))
  (placementThroughLeafFrame (priorReturnedBA run) (placedProductionInput (root4PriorPlacement run)) (root4Appended run)
    (\n, parent, fiber, found, declared => originalChildBackAcrossRoot 4 (originalLeaf (root4Appended run))
      (setFiberLifecycle (freshFiber (anchorComponent True) Root) (Active id EmptyView)) Refl
      (root4CheckedActive (originalRoot4Frame run)) n parent fiber found declared))
  (root5InRoot45 step5)
  (\n, parent, fiber, found, declared => originalChildBackAcrossRoot 5 (originalLeaf (root5InRoot45 step5))
    (setFiberLifecycle (freshFiber (anchorComponent False) Root) (Active id EmptyView)) Refl
    (activeRoot5 (originalRoot45Cells run step5)) n parent fiber found declared)
