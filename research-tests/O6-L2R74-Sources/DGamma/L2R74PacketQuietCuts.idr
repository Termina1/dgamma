module DGamma.L2R74PacketQuietCuts

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R2SmallStates
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R32PhysicalCuts
import DGamma.L2R72KeylessPacketRemoval
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts

%default total
%unbound_implicits off

||| Prefix the exact five checked packet edges. Only the last edge needs
||| to inspect a row: its own native Child5 source declares no provisions.
export
0 packetQuietCuts :
  (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) -> (packet : CoreNativePacket states) ->
  (seed : Component Bool (\_ => Unit) Unit String) ->
  {initial, final : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (past : Transitions initial (states 0)) -> (tail : Transitions (states 5) final) ->
  (0 next : (continued : Transitions initial (states 5)) ->
    ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed continued tail) ->
  ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed past
    (appendTransitions (assembledTrace (assembleCoreNative states packet)) tail)
packetQuietCuts states packet seed {initial} past tail next =
  NativeCutStep Refl (NativeCutStep Refl (NativeCutStep Refl (NativeCutStep Refl
    (NativeCutStep (keylessPacketRemoval states packet seed) (next completed)))))
  where
    insert : Transition (states 0) (states 1)
    insert = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 (ChildOf 2) (smallComponent False)) OInsertTag (insertEdge packet)

    begin : Transition (states 1) (states 2)
    begin = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) LBeginTag (beginEdge packet)

    finish : Transition (states 2) (states 3)
    finish = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag (finishEdge packet)

    retire : Transition (states 3) (states 4)
    retire = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 5) ORetireTag (retireEdge packet)

    remove : Transition (states 4) (states 5)
    remove = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) ORemoveTag (removeEdge packet)

    completed : Transitions initial (states 5)
    completed = appendTransitions
      (appendTransitions (appendTransitions (appendTransitions (appendTransitions past (MoreTransitions insert NoTransitions))
        (MoreTransitions begin NoTransitions)) (MoreTransitions finish NoTransitions)) (MoreTransitions retire NoTransitions))
      (MoreTransitions remove NoTransitions)
