module DGamma.L2R62ReachHostShapes

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP4RuntimeBindings
import DGamma.L2R14ActionShapes
import DGamma.L2R61OwnedHostLife
import DGamma.L2R62CheckedHostSnapshots
import DGamma.L2R62ReachedHostShapes

%default total
%unbound_implicits off

||| Produce both tagged shapes from the checked rules at the actual cuts.
export
0 reachHostShapes : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {ambient : world} ->
  (host : OwnedHostLife {name} {key} {world} {error} {value} ne ke actor ambient) ->
  (before, opened, finished : SystemState name key value world error) ->
  (0 sameAmbient : worldState before = ambient) ->
  (0 initial : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry before) = Just (hostInitial host)) ->
  (0 began : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (LBegin actor) before = Just (LBeginTag, opened)) ->
  (0 done : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (LAdvance actor) opened = Just (LFinishTag, finished)) ->
  ReachedHostShapes host before opened finished
reachHostShapes host before opened finished sameAmbient initial began done =
  case checkedHostSnapshots host before opened finished sameAmbient initial began done of
    (openSnapshot, finishSnapshot) => MkReachedHostShapes
      (MkNativeActionShape opened began openSnapshot) (MkNativeActionShape finished done finishSnapshot) Refl Refl
