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

||| A root birth in a native append of any checked empty leaf continuation
||| must still be a located action in the literal old trace. The supplied
||| prefix location retains exactly its source, step and ordinal.
export
0 rootBeforeLeafTail : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 roster : List name} ->
  {0 first, cut, end : SystemState name key value world error} ->
  (past : Transitions first cut) -> (life : EmptyLeafLife ne ke roster cut end) ->
  {0 root : name} -> {0 comp : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) (appendTransitions past (leafLifeTrace ne ke life))) ->
  NativePrefixLocation past {tail = leafLifeTrace ne ke life} birth
rootBeforeLeafTail ne ke past life birth = case classifyNativeAppend past (leafLifeTrace ne ke life) birth of
  Left native => native
  Right outside => case nativeLocationInSuffix past (leafLifeTrace ne ke life) birth outside of
    MkNativeSuffixLocation between _ exact => absurd
      (locatedSatisfiesWord (\action => isLifecycleAction action = True) (leafWordLifecycle ne ke life)
        (MkLocatedActionOccurrence (actionBeforeState birth) (actionAfterState birth) between
          (locatedTransition birth) (afterActionOccurrence birth) (locatedAction birth) exact))
