module DGamma.L2R108TargetUnderChosenFrame

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R108ChosenChildFrame

%default total
%unbound_implicits off

||| During the two owner controls, both fresh heads are inactive. The
||| native first-active-provider read sees exactly the shared tail, even
||| if the moved Root declares provisions. The child payload is arbitrary
||| and the consumer uses its own original name/key decisions.
export
0 targetUnderNativeChildRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {root, chosen, parentName : name} -> {comp, child : Component key value world error} ->
  (0 old, current : SystemState name key value world error) ->
  (owner : Fiber name key value world error) ->
  (0 frame : ChosenChildFrame chosen root comp (freshFiber child (ChildOf parentName)) old current) ->
  targetFiber @{ne} @{ke} owner (registry current) =
    targetFiber @{ne} @{ke} owner (registry old)
targetUnderNativeChildRoot ne ke old current (MkFiber comp home True table life) frame = Refl
targetUnderNativeChildRoot {name} {key} {world} {error} {value} ne ke {root} {chosen} {parentName} {comp} {child} old current (MkFiber owner home False table life) (MkChosenChildFrame rows left right) =
  resolve (dependencies (componentDependencies owner))
  where
    0 provider : (wanted : key) ->
      providerOf @{ne} @{ke} {name} {key} {world} {error}
        {value} wanted (registry current) =
      providerOf @{ne} @{ke} {name} {key} {world} {error}
        {value} wanted (registry old)
    provider wanted = trans (cong scan (cong snapshotBindings right)) (sym (cong scan (cong snapshotBindings left)))
      where
        scan : List (Binding name (FiberAt name key value world error)) -> Maybe name
        scan = providerIn @{ne} @{ke} wanted

    0 resolve : (deps : List key) -> resolveView @{ne} @{ke}
      {name} {key} {world} {error} {value} deps (registry current) =
      resolveView @{ne} @{ke}
        {name} {key} {world} {error} {value} deps (registry old)
    resolve [] = Refl
    resolve (wanted :: tail) = observe (providerOf @{ne} @{ke}
      {name} {key} {world} {error} {value} wanted (registry old)) Refl
      where
        0 observe : (seen : Maybe name) -> (0 read : providerOf @{ne} @{ke}
          {name} {key} {world} {error} {value} wanted (registry old) = seen) ->
          resolveView @{ne} @{ke}
            {name} {key} {world} {error} {value} (wanted :: tail) (registry current) =
          resolveView @{ne} @{ke}
            {name} {key} {world} {error} {value} (wanted :: tail) (registry old)
        observe Nothing read = rewrite trans (provider wanted) read in rewrite read in Refl
        observe (Just found) read = rewrite trans (provider wanted) read in rewrite read in
          cong (map (ProviderView found)) (resolve tail)
