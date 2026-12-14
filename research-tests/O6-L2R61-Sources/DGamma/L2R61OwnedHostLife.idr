module DGamma.L2R61OwnedHostLife

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus

%default total
%unbound_implicits off

||| Native local two-rule semantics in a fixed ambient. A producer
||| supplies one fixed opening row and one fixed final row, with the
||| actual evaluator equations on every registry having the readback.
public export
record OwnedHostLife {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key) (actor : name) (ambient : world) where
  constructor MkOwnedHostLife
  hostInitial, hostOpened, hostDone : Fiber name key value world error
  0 hostBeginRaw : (cells : Registry name key value world error) ->
    (0 occupied : lookupFiber {name} {key} {world} {error} {value} @{ne} actor cells = Just hostInitial) ->
    applyAction {name} {key} {world} {error} {value} @{ne} @{ke} (LBegin actor) (MkSystemState ambient cells) =
      Just (LBeginTag, MkSystemState ambient
        (replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor hostOpened cells))
  0 hostFinishRaw : (cells : Registry name key value world error) ->
    (0 occupied : lookupFiber {name} {key} {world} {error} {value} @{ne} actor cells = Just hostOpened) ->
    applyAction {name} {key} {world} {error} {value} @{ne} @{ke} (LAdvance actor) (MkSystemState ambient cells) =
      Just (LFinishTag, MkSystemState ambient
        (replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} actor hostDone cells))
