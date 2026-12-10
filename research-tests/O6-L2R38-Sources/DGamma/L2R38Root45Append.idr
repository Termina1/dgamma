module DGamma.L2R38Root45Append

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R38ExactAppend
import DGamma.L2R38ReturnedRoot4At
import DGamma.L2R38Root4Frame
import DGamma.L2R38PairedRoot4Frame
import DGamma.L2R38Root5Stages
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose on exactly the Root4-extended paths, with no supplied Root5
||| successor. Each framed endpoint is consumed independently.
export
0 appendRoot5OnFrames : {0 aCut, bCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> {0 reached : Transitions (siblingState 0) bCut} ->
  (step4 : PhysicalLeafAppend 4 original reached) ->
  (0 before5AB : Root4Frame aCut (afterOriginalLeaf step4)) ->
  (0 before5BA : Root4Frame bCut (afterReachedLeaf step4)) ->
  PhysicalLeafAppend 5
    (appendTransitions original (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (originalLeaf step4)))
    (appendTransitions reached (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf step4)))
appendRoot5OnFrames step4 before5AB before5BA = appendPhysicalLeaf (appendedExact step4)
  (startRoot5FromFrame (afterOriginalLeaf step4) before5AB)
  (startRoot5FromFrame (afterReachedLeaf step4) before5BA)
