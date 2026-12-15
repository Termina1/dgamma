module DGamma.L2R72RootRowAtSource

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3

%default total
%unbound_implicits off

||| Decode the source-specific Boolean used by CP3 Retire.
||| Lookup and parent are separately observed at that very source.
export
0 rootRowAtSource : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (before : SystemState name key value world error) ->
  (0 isRoot : rootInputAtSource name key world error value ne (ORetire actor) before = True) ->
  (row : Fiber name key value world error **
    (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry before) = Just row, fiberParent row = Root))
rootRowAtSource {name} {key} {world} {error} {value} ne actor before isRoot =
  observe (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry before)) Refl
  where
    0 observeParent : (row : Fiber name key value world error) ->
      (0 found : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry before) = Just row) ->
      (parent : Parent name) -> (0 read : fiberParent row = parent) -> fiberParent row = Root
    observeParent row found Root read = read
    observeParent row found (ChildOf owner) read = absurd (trans (sym observed) isRoot)
      where
        0 observed : rootInputAtSource name key world error value ne (ORetire actor) before = False
        observed = rewrite found in rewrite read in Refl

    0 observe : (seen : Maybe (Fiber name key value world error)) ->
      (0 found : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry before) = seen) ->
      (row : Fiber name key value world error **
        (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry before) = Just row, fiberParent row = Root))
    observe Nothing found = absurd (trans (sym observed) isRoot)
      where
        0 observed : rootInputAtSource name key world error value ne (ORetire actor) before = False
        observed = rewrite found in Refl
    observe (Just row) found = (row ** (found, observeParent row found (fiberParent row) Refl))
