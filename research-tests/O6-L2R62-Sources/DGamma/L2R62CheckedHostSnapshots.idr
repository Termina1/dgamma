module DGamma.L2R62CheckedHostSnapshots

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R15OperationSnapshots
import DGamma.L2R61OwnedHostLife
import DGamma.L2R62OwnedHostReadback

%default total
%unbound_implicits off

||| The actual Begin and Finish on a host leg have their complete raw
||| replacement snapshots. The actual midpoint is used as the source
||| of the second expected replacement, including its whole registry.
export
0 checkedHostSnapshots : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {ambient : world} ->
  (host : OwnedHostLife {name} {key} {world} {error} {value} ne ke actor ambient) ->
  (0 before, opened, finished : SystemState name key value world error) ->
  (0 sameAmbient : worldState before = ambient) ->
  (0 initial : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry before) = Just (hostInitial host)) ->
  (0 began : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (LBegin actor) before = Just (LBeginTag, opened)) ->
  (0 done : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (LAdvance actor) opened = Just (LFinishTag, finished)) ->
  (runtimeSnapshot opened = MkRuntimeSnapshot ambient (replaceEntries {key = name} {value = FiberAt name key value world error}
    @{ne} actor (hostOpened host) (bindings (registry before))),
   runtimeSnapshot finished = MkRuntimeSnapshot ambient (replaceEntries {key = name} {value = FiberAt name key value world error}
    @{ne} actor (hostDone host) (bindings (registry opened))))
checkedHostSnapshots {name} {key} {world} {error} {value} {ne} {ke} {actor} host
  (MkSystemState startWorld cells) opened finished Refl initial began done =
  (trans (cong runtimeSnapshot openExact) (nativeReplaceSnapshot ne actor (hostOpened host) startWorld cells),
   trans (cong runtimeSnapshot doneExact) (trans (nativeReplaceSnapshot ne actor (hostDone host) startWorld openCells)
     (cong (\s => MkRuntimeSnapshot startWorld (replaceEntries {key = name} {value = FiberAt name key value world error}
       @{ne} actor (hostDone host) (bindings (registry s)))) (sym openExact))))
  where
    openCells, doneCells : Registry name key value world error
    openCells = replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor (hostOpened host) cells
    doneCells = replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor (hostDone host) openCells

    0 openExact : opened = MkSystemState startWorld openCells
    openExact = cong snd (justInjective (trans (sym (checkedActionProjects ne ke (LBegin actor)
      (MkSystemState startWorld cells) opened LBeginTag began)) (hostBeginRaw host cells initial)))

    0 doneExact : finished = MkSystemState startWorld doneCells
    doneExact = cong snd (justInjective (trans (sym (replace
      {p = \s => applyAction {name} {key} {world} {error} {value} @{ne} @{ke} (LAdvance actor) s = Just (LFinishTag, finished)}
      openExact (checkedActionProjects ne ke (LAdvance actor) opened finished LFinishTag done)))
        (hostFinishRaw host openCells (fst (ownedHostReadback host cells initial)))))
