module DGamma.L2R62ForeignLookupPastPair

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Distinct rows survive the exact two native updates, including the
||| midpoint. This is a read of the reached registry, not a row assumed
||| at the later actor's start cut.
export
0 foreignLookupPastPair : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (selected, actor : name) ->
  (0 foreign : Not (selected = actor)) ->
  (0 before, opened, finished : SystemState name key value world error) ->
  (0 began : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (LBegin actor) before = Just (LBeginTag, opened)) ->
  (0 closed : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (LAdvance actor) opened = Just (LFinishTag, finished)) ->
  (lookupFiber {name} {key} {world} {error} {value} @{ne} selected (registry opened) =
     lookupFiber {name} {key} {world} {error} {value} @{ne} selected (registry before),
   lookupFiber {name} {key} {world} {error} {value} @{ne} selected (registry finished) =
     lookupFiber {name} {key} {world} {error} {value} @{ne} selected (registry before))
foreignLookupPastPair {name} {key} {world} {error} {value} ne ke selected actor foreign before opened finished began closed =
  (openFrame, trans closeFrame openFrame)
  where
    0 openFrame : lookupFiber {name} {key} {world} {error} {value} @{ne} selected (registry opened) =
      lookupFiber {name} {key} {world} {error} {value} @{ne} selected (registry before)
    openFrame = systemLocalUpdateForeign ne selected actor foreign before opened
      (applyActionLocalUpdate ne ke (LBegin actor) before opened LBeginTag
        (checkedActionProjects ne ke (LBegin actor) before opened LBeginTag began))

    0 closeFrame : lookupFiber {name} {key} {world} {error} {value} @{ne} selected (registry finished) =
      lookupFiber {name} {key} {world} {error} {value} @{ne} selected (registry opened)
    closeFrame = systemLocalUpdateForeign ne selected actor foreign opened finished
      (applyActionLocalUpdate ne ke (LAdvance actor) opened finished LFinishTag
        (checkedActionProjects ne ke (LAdvance actor) opened finished LFinishTag closed))
