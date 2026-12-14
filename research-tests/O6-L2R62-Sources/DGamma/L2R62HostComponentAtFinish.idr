module DGamma.L2R62HostComponentAtFinish

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorTrace
import DGamma.L2R61OwnedHostLife
import DGamma.L2R62CheckedHostReadback

%default total
%unbound_implicits off

||| Follow the initial component through the two actual native rules to
||| the common callback payload. Its static declaration need not be
||| unfolded out of a dependent package containing a captured inverse.
export
0 hostComponentAtFinish : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {ambient : world} ->
  (host : OwnedHostLife {name} {key} {world} {error} {value} ne ke actor ambient) ->
  (cells : Registry name key value world error) ->
  (0 middle, after : SystemState name key value world error) ->
  (0 occupied : lookupFiber {name} {key} {world} {error} {value} @{ne} actor cells = Just (hostInitial host)) ->
  (0 began : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (LBegin actor) (MkSystemState ambient cells) = Just (LBeginTag, middle)) ->
  (0 finished : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (LAdvance actor) middle = Just (LFinishTag, after)) ->
  (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry after) = Just (hostDone host),
   fiberComponent (hostDone host) = fiberComponent (hostInitial host))
hostComponentAtFinish {ne} {ke} {actor} {ambient} host cells middle after occupied began finished =
  case checkedHostReadback host cells middle after occupied began finished of
    (readOpen, readDone) => (readDone, trans
      (checkedStepPreservesPresentComponent ne ke actor (LAdvance actor) LFinishTag
        middle after finished (hostOpened host) (hostDone host) readOpen readDone)
      (checkedStepPreservesPresentComponent ne ke actor (LBegin actor) LBeginTag
        (MkSystemState ambient cells) middle began (hostInitial host) (hostOpened host) occupied readOpen))
