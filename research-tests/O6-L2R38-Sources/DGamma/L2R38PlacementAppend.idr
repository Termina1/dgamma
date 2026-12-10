module DGamma.L2R38PlacementAppend

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R36PlacedPair
import DGamma.L2R38ExactAppend
import Data.DPair
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| The two real Root4 singleton lifespines can be eliminated against
||| this very placement. The original support cut and independently
||| reached cut cannot be interchanged in the arguments.
export
0 appendRoot4AtPlacement :
  {0 aCut, bCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} ->
  {0 actual : Transitions (siblingState 0) bCut} ->
  (prior : PlacedSiblingPair original actual) ->
  (left : (aEnd : SystemState Nat Bool (\key => Unit) Unit String **
    EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] aCut aEnd)) ->
  (right : (bEnd : SystemState Nat Bool (\key => Unit) Unit String **
    EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] bCut bEnd)) ->
  PhysicalLeafAppend 4 original actual
appendRoot4AtPlacement prior left right = appendPhysicalLeaf (placedCursor prior) left right
