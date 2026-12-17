module DGamma.L2R62OwnedHostReadback

import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R61OwnedHostLife

%default total
%unbound_implicits off

||| Read the acting row from each of the exact host evaluator targets.
||| The second read uses the reached first replacement, not a new input.
export
0 ownedHostReadback : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {ambient : world} ->
  (host : OwnedHostLife {name} {key} {world} {error} {value} ne ke actor ambient) ->
  (cells : Registry name key value world error) ->
  (0 occupied : lookupFiber {name} {key} {world} {error} {value} @{ne} actor cells = Just (hostInitial host)) ->
  (lookupFiber {name} {key} {world} {error} {value} @{ne} actor
      (replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor (hostOpened host) cells) = Just (hostOpened host),
   lookupFiber {name} {key} {world} {error} {value} @{ne} actor
      (replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor (hostDone host)
        (replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor (hostOpened host) cells)) = Just (hostDone host))
ownedHostReadback {name} {key} {world} {error} {value} {ne} {actor} host cells occupied =
  (opened, lookupReplacedFiber {name} {key} {world} {error} {value} @{ne} actor (hostOpened host) (hostDone host)
    (replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor (hostOpened host) cells) opened)
  where
    0 opened : lookupFiber {name} {key} {world} {error} {value} @{ne} actor
      (replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor (hostOpened host) cells) = Just (hostOpened host)
    opened = lookupReplacedFiber {name} {key} {world} {error} {value} @{ne} actor (hostInitial host) (hostOpened host) cells occupied
