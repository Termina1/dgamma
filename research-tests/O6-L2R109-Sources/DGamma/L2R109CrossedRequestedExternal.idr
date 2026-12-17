module DGamma.L2R109CrossedRequestedExternal

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72CrossedCoreExternal
import DGamma.L2R108OldRequestWord
import DGamma.L2R109RequestedTape
import DGamma.L2R109RequestedChildPacketInternal

%default total
%unbound_implicits off

||| Match the literal Root and skip two independently authenticated
||| internal packets. The component identities of internal births are
||| not required for this external-order relation.
export
0 crossedRequestedExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (observe : DecEq name) -> (owner, child, root : name) ->
  (moving, oldComp, reachedComp : Component key value world error) ->
  {0 a, b, late, reached, x, y : SystemState name key value world error} ->
  (oldCore : Transitions a b) -> (lateRoot : Transition b late) ->
  (0 lateLabel : transitionAction lateRoot = OInsert root Root moving) ->
  (oldTail : Transitions late x) -> {0 reachedCore : Transitions a reached} -> (reachedTail : Transitions reached y) ->
  RequestedTape oldCore (oldRequestWord owner child oldComp) ->
  RequestedTape reachedCore ((OInsert root Root moving, OInsertTag) :: oldRequestWord owner child reachedComp) ->
  SameExternalOrchestration observe oldTail reachedTail ->
  SameExternalOrchestration observe (appendTransitions oldCore (MoreTransitions lateRoot oldTail))
    (appendTransitions reachedCore reachedTail)
crossedRequestedExternal observe owner child root moving oldComp reachedComp oldCore lateRoot lateLabel oldTail reachedTail oldSeen
    (RequestsStep early {tail = reachedFive} earlyLabel _ reachedSeen) later =
  crossedCoreExternal observe (OInsert root Root moving) oldCore reachedFive
    (requestedChildPacketInternal observe owner child oldComp oldSeen)
    (requestedChildPacketInternal observe owner child reachedComp reachedSeen)
    lateRoot early lateLabel earlyLabel (RootInsertStep lateLabel) (RootInsertStep earlyLabel) oldTail reachedTail later
