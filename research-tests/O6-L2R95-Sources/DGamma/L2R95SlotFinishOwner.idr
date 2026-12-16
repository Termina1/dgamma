module DGamma.L2R95SlotFinishOwner

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R71NativeFinishPlan
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketActionForm
import DGamma.L2R93PacketExpectedTag
import DGamma.L2R93PacketEdge
import DGamma.L2R94SlotInput
import DGamma.L2R95NativeLookupObservation
import DGamma.L2R95FinishOwnerPresent

%default total
%unbound_implicits off

||| Follow the opened Owner2 carried from Begin into the true Finish plan.
||| This is erased reasoning about the checked Finish, not a lifecycle trial.
export
0 slotFinishOwner : (obs : DecEq Nat) -> {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (edge : Transition a b) -> (0 seen : PacketEdge OwnerFinish edge) -> (0 input : SlotInput obs (Just OwnerFinish) a) ->
  (row : Fiber Nat Bool (\_ => Unit) Unit String ** lookupFiber @{obs} 2 (registry b) = Just row)
slotFinishOwner obs {a = MkSystemState ambient cells} {b} (Fired ne ke op tag checked) seen input =
  case seen of
    SeenPacketEdge form _ rightTag => case form of
      FinishForm => case rightTag of
        Refl => case input of
          FinishInput _ _ opened readOwner => consume
            (finishOwnerPresent ne ke 2 ambient cells b (trans
              (nativeLookupObservation ne obs 2 (MkSystemState ambient cells)) readOwner)
              (nativeFinishPlan ne ke 2 ambient cells opened b (trans
                (nativeLookupObservation ne obs 2 (MkSystemState ambient cells)) readOwner) checked))
  where
    0 consume : (row : Fiber Nat Bool (\_ => Unit) Unit String ** lookupFiber @{ne} 2 (registry b) = Just row) ->
      (row : Fiber Nat Bool (\_ => Unit) Unit String ** lookupFiber @{obs} 2 (registry b) = Just row)
    consume (row ** found) = (row ** trans (nativeLookupObservation obs ne 2 b) found)
