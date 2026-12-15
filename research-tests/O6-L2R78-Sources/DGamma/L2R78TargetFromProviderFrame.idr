module DGamma.L2R78TargetFromProviderFrame

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R71ViewPointwise

%default total
%unbound_implicits off

||| A live owner's target depends on ordered provider selection. A
||| retired owner's target is absent on each side independently.
export
0 targetFromProviderFrame : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (row : Fiber name key value world error) ->
  (old, new : Registry name key value world error) ->
  (0 providers : (wanted : key) -> providerOf @{ne} @{ke} {name} {key} {world} {error} {value} wanted new =
    providerOf @{ne} @{ke} {name} {key} {world} {error} {value} wanted old) ->
  targetFiber @{ne} @{ke} {name} {key} {world} {error} {value} row new = targetFiber @{ne} @{ke} {name} {key} {world} {error} {value} row old
targetFromProviderFrame ne ke (MkFiber component parent False table life) old new providers =
  viewPointwise ne ke new old providers (dependencies (componentDependencies component))
targetFromProviderFrame ne ke (MkFiber component parent True table life) old new providers = Refl
