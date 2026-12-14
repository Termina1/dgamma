module DGamma.L2R62CheckedHostReadback

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R61OwnedHostLife
import DGamma.L2R62OwnedHostReadback

%default total
%unbound_implicits off

||| Reconcile a native pair's actual after-states with the shared host
||| payloads by checked evaluator determinism. The Finish is instantiated
||| at the replacement reached by Begin, with the same captured callback.
export
0 checkedHostReadback : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {ambient : world} ->
  (host : OwnedHostLife {name} {key} {world} {error} {value} ne ke actor ambient) ->
  (cells : Registry name key value world error) ->
  (0 middle, after : SystemState name key value world error) ->
  (0 occupied : lookupFiber {name} {key} {world} {error} {value} @{ne} actor cells = Just (hostInitial host)) ->
  (0 began : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (LBegin actor) (MkSystemState ambient cells) = Just (LBeginTag, middle)) ->
  (0 finished : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (LAdvance actor) middle = Just (LFinishTag, after)) ->
  (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry middle) = Just (hostOpened host),
   lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry after) = Just (hostDone host))
checkedHostReadback {name} {key} {world} {error} {value} {ne} {ke} {actor} {ambient} host cells middle after occupied began finished =
  case ownedHostReadback host cells occupied of
    (readOpen, readDone) => (replace {p = \s => lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry s) = Just (hostOpened host)}
      (sym openExact) readOpen,
      replace {p = \s => lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry s) = Just (hostDone host)}
        (sym (doneExact readOpen)) readDone)
  where
    openCells, doneCells : Registry name key value world error
    openCells = replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor (hostOpened host) cells
    doneCells = replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor (hostDone host) openCells

    0 openExact : middle = MkSystemState ambient openCells
    openExact = cong snd (justInjective (trans (sym (checkedActionProjects ne ke (LBegin actor)
      (MkSystemState ambient cells) middle LBeginTag began)) (hostBeginRaw host cells occupied)))

    0 doneExact : (0 opened : lookupFiber {name} {key} {world} {error} {value} @{ne} actor openCells = Just (hostOpened host)) ->
      after = MkSystemState ambient doneCells
    doneExact opened = cong snd (justInjective (trans (sym (replace
      {p = \s => applyAction {name} {key} {world} {error} {value} @{ne} @{ke} (LAdvance actor) s = Just (LFinishTag, after)}
      openExact (checkedActionProjects ne ke (LAdvance actor) middle after LFinishTag finished)))
        (hostFinishRaw host openCells opened)))
