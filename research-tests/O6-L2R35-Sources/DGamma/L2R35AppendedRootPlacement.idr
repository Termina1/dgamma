module DGamma.L2R35AppendedRootPlacement

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R23ChainWord
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R32PhysicalCuts
import DGamma.L2R33AppendedLocations
import DGamma.L2R33LocatedPrefix
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R35NativeRootPlacement
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Independently inspect every actual appended native edge. Such a tail
||| cannot introduce another root birth or change any earlier birth cut.
export
0 leafWordLifecycle : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 roster : List name} ->
  {0 start, end : SystemState name key value world error} ->
  (life : EmptyLeafLife ne ke roster start end) ->
  All (\action => isLifecycleAction action = True) (chainWord (leafLifeTrace ne ke life))
leafWordLifecycle ne ke LeafLifeDone = []
leafWordLifecycle ne ke (LeafLifeThen actor begins ends more) = Refl :: Refl :: leafWordLifecycle ne ke more
