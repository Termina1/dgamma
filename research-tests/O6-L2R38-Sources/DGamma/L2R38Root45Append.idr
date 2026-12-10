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

||| Specialize exact composition to an observed returned placement; the
||| input is that pair, not a prescribed target or a substitute fixture.
export
0 appendRoot5OnReturned : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  PhysicalLeafAppend 5
    (appendTransitions original (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (originalLeaf (root4Appended run))))
    (appendTransitions
      (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace (routeBAPrior run)))
        (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childBALife run)))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf (root4Appended run))))
appendRoot5OnReturned run = appendRoot5OnFrames (root4Appended run) (originalRoot4Frame run) (reachedRoot4Frame run)

||| Return the earlier BA spine through its actual release and Child3
||| constructors. Consumers may specialize it without a closed state.
public export
0 priorReturnedBA : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  Transitions (siblingState 0) (childBAEnd run)
priorReturnedBA run = appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace (routeBAPrior run)))
  (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childBALife run))
