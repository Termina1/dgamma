module DGamma.L2R38ActualRoot45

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
import DGamma.L2R38ActualRoot4
import DGamma.L2R38Root45Append
import Data.DPair
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Root5's continuation is indexed by the same actual Root4 append,
||| including its two separate physical itineraries, not just its cuts.
public export
record Root5OnStage {0 aCut, bCut : SystemState Nat Bool (\key => Unit) Unit String}
  {0 original : Transitions (siblingState 0) aCut} {0 reached : Transitions (siblingState 0) bCut}
  (0 stage4 : PhysicalLeafAppend 4 original reached) where
  constructor MkRoot5OnStage
  root5InRoot45 : PhysicalLeafAppend 5
    (appendTransitions original
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (originalLeaf stage4)))
    (appendTransitions reached
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf stage4)))

||| The actual AB and independently returned BA execute Root4 and Root5,
||| without prescribing either successor or using R33's distinct fixture.
export
0 actualRoot45Exact :
  (aCut : SystemState Nat Bool (\key => Unit) Unit String **
   original : Transitions (siblingState 0) aCut **
   run : ReturnedRoot4At original ** Root5OnStage (root4Appended run))
actualRoot45Exact = case actualRoot4Exact of
  (aCut ** original ** run) => (aCut ** original ** run ** MkRoot5OnStage (appendRoot5OnReturned run))
