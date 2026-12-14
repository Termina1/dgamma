module DGamma.L2R62ReachedHostShapes

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP4RuntimeBindings
import DGamma.L2R14ActionShapes
import DGamma.L2R61OwnedHostLife

%default total
%unbound_implicits off

||| Both native rule shapes tied to the actual reached states. In
||| particular the Finish shape really has LFinishTag, not only an
||| occurrence of LAdvance with a physical slot number.
public export
record ReachedHostShapes {name, key, world, error : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key} {actor : name} {ambient : world}
  (host : OwnedHostLife {name} {key} {world} {error} {value} ne ke actor ambient)
  (before, opened, finished : SystemState name key value world error) where
  constructor MkReachedHostShapes
  beginShape : NativeActionShape name key world error value ne ke (LBegin actor) before LBeginTag
    (MkRuntimeSnapshot ambient (replaceEntries {key = name} {value = FiberAt name key value world error}
      @{ne} actor (hostOpened host) (bindings (registry before))))
  finishShape : NativeActionShape name key world error value ne ke (LAdvance actor) opened LFinishTag
    (MkRuntimeSnapshot ambient (replaceEntries {key = name} {value = FiberAt name key value world error}
      @{ne} actor (hostDone host) (bindings (registry opened))))
  0 beginTargetExact : shapeTarget beginShape = opened
  0 finishTargetExact : shapeTarget finishShape = finished
