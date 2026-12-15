module DGamma.L2R76MixedRemoveRead

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.Metatheory
import DGamma.L2R75CheckedReplay
import DGamma.L2R75NativeRequests
import DGamma.L2R75MixedPacketRead
import DGamma.L2R76FourCutRequests
import DGamma.L2R76MixedFourWidth

%default total
%unbound_implicits off

||| Read the checked edge at the independently established width-one cut.
||| Label/tag readback refines that edge; it does not choose its endpoint.
export
0 mixedRemoveRead : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (middle : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  (edge : Transition (mixedInserted middle) (replayedEnd (mixedCoreRest middle)) **
    (replayedTape (mixedCoreRest middle) = MoreTransitions edge NoTransitions,
      transitionAction edge = ORemove 5, transitionTag edge = ORemoveTag))
mixedRemoveRead {actual} middle = case mixedFourWidth middle of
  (edge ** exact) =>
    case inspectEdge edge (trans (sym (cong nativeRequests exact))
      (trans (replayedRequests (mixedCoreRest middle)) (fourCutRequests actual (mixedCut middle)))) of
      (action, tag) => (edge ** (exact, action, tag))
  where
    0 inspectEdge : {a, b : SystemState Nat Bool (\_ => Unit) Unit String} -> (edge : Transition a b) ->
      (0 readback : nativeRequests (MoreTransitions edge NoTransitions) = [(ORemove 5, ORemoveTag)]) ->
      (transitionAction edge = ORemove 5, transitionTag edge = ORemoveTag)
    inspectEdge (Fired ne ke action tag checked) readback =
      (cong fst (justInjective (cong head' readback)), cong snd (justInjective (cong head' readback)))
