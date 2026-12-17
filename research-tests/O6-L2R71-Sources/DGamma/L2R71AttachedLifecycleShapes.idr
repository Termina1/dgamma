module DGamma.L2R71AttachedLifecycleShapes

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R14ActionShapes
import DGamma.L2R15LocalShapeAssembly
import DGamma.L2R63AttachedLifecycleShapeObligation
import DGamma.L2R71PacketActorRead
import DGamma.L2R71PacketBeginShapes
import DGamma.L2R71PacketFinishShapes

%default total
%unbound_implicits off

||| Inhabit the original R63 shape-producer type for arbitrary native
||| PacketPassage at its exact actor2/child5/Unit interface. Only the original
||| native packet and checked late Root remain; no lifecycle shape is supplied.
export
0 attachedLifecycleShapes : AttachedLifecycleShapeObligation
attachedLifecycleShapes oldStates newStates passage lateState lateChecked =
  case packetActorRead oldStates (passageOldPacket passage) of
    (actor ** occupied) => case packetBeginShapes oldStates newStates passage actor occupied of
      (begun ** (oldBegin, newBegin)) =>
        case packetFinishShapes oldStates newStates passage actor begun occupied oldBegin newBegin of
          (finished ** (oldFinish, newFinish)) =>
            localShapesFromLifecycle oldStates newStates passage lateState lateChecked begun finished
              (oldBegin, oldFinish) (newBegin, newFinish)
