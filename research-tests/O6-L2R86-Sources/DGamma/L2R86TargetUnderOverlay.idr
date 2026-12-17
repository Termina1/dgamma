module DGamma.L2R86TargetUnderOverlay

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R86RootOverlay

%default total
%unbound_implicits off

||| At an actual ordered Root overlay, each first active provider is
||| unchanged. Transport the native target query, not the evaluator result.
export
0 targetUnderOverlay : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (inserted : Component key value world error) ->
  (row : Fiber name key value world error) -> (before, current : SystemState name key value world error) ->
  (0 overlay : runtimeSnapshot current = rootOverlay root inserted (runtimeSnapshot before)) ->
  targetFiber @{ne} @{ke} row (registry current) = targetFiber @{ne} @{ke} row (registry before)
targetUnderOverlay ne ke root inserted (MkFiber comp home True table life) before current overlay = Refl
targetUnderOverlay {name} {key} {world} {error} {value} ne ke root inserted (MkFiber comp home False table life) before current overlay =
  resolve (dependencies (componentDependencies comp))
  where
    0 providerFrame : (wanted : key) ->
      providerOf @{ne} @{ke} {name} {key} {world} {error} {value} wanted (registry current) =
      providerOf @{ne} @{ke} {name} {key} {world} {error} {value} wanted (registry before)
    providerFrame wanted = trans (cong (providerIn @{ne} @{ke} {name} {key} {world} {error} {value} wanted)
      (cong snapshotBindings overlay)) Refl

    0 resolve : (deps : List key) ->
      resolveView @{ne} @{ke} {name} {key} {world} {error} {value} deps (registry current) =
      resolveView @{ne} @{ke} {name} {key} {world} {error} {value} deps (registry before)
    resolve [] = Refl
    resolve (wanted :: tail) = observe (providerOf @{ne} @{ke} {name} {key} {world} {error} {value} wanted (registry before)) Refl
      where
        0 observe : (seen : Maybe name) ->
          (0 read : providerOf @{ne} @{ke} {name} {key} {world} {error} {value} wanted (registry before) = seen) ->
          resolveView @{ne} @{ke} {name} {key} {world} {error} {value} (wanted :: tail) (registry current) =
          resolveView @{ne} @{ke} {name} {key} {world} {error} {value} (wanted :: tail) (registry before)
        observe Nothing read = rewrite trans (providerFrame wanted) read in rewrite read in Refl
        observe (Just provider) read = rewrite trans (providerFrame wanted) read in rewrite read in
          cong (map (ProviderView provider)) (resolve tail)
