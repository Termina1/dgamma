module DGamma.L2R61RunOwnedHostLife

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R35LeafSuffix
import DGamma.L2R61OwnedHostLife
import DGamma.L2R61OwnedPairChecked

%default total
%unbound_implicits off

||| Run the two evaluator checks on these actual bindings. The reached
||| cell is read from the first replacement before applying the Finish.
export
0 runOwnedHostLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {ambient : world} ->
  (host : OwnedHostLife {name} {key} {world} {error} {value} ne ke actor ambient) ->
  (cells : Registry name key value world error) ->
  (0 occupied : lookupFiber {name} {key} {world} {error} {value} @{ne} actor cells = Just (hostInitial host)) ->
  (0 valid : registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke}
    (MkSystemState {name} {key} {world} {error} {value} ambient cells) = True) ->
  EmptyLeafLife {name} {key} {world} {error} {value} ne ke [actor] (MkSystemState {name} {key} {world} {error} {value} ambient cells)
    (MkSystemState {name} {key} {world} {error} {value} ambient (replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor (hostDone host)
      (replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor (hostOpened host) cells)))
runOwnedHostLife {name} {key} {world} {error} {value} {ne} {ke} {actor} {ambient} host cells occupied valid =
  ownedPairChecked {name} {key} {world} {error} {value} ne ke actor (MkSystemState {name} {key} {world} {error} {value} ambient cells) (MkSystemState {name} {key} {world} {error} {value} ambient opened) (MkSystemState {name} {key} {world} {error} {value} ambient finished)
    valid (hostBeginRaw host cells occupied)
    (hostFinishRaw host opened (lookupReplacedFiber {name} {key} {world} {error} {value} @{ne} actor (hostInitial host) (hostOpened host) cells occupied))
  where
    opened : Registry name key value world error
    opened = replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor (hostOpened host) cells

    finished : Registry name key value world error
    finished = replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor (hostDone host) opened
