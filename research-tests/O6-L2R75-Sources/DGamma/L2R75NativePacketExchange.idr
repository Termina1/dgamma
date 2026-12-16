module DGamma.L2R75NativePacketExchange

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore

%default total
%unbound_implicits off

||| This is one whole-packet move, not five primitive root passages.
||| The one physical prefix ends at oldStates 0 on both sides. The checked
||| Root has the same name and component in both orders. The two cores are
||| executions, not a copied list of labels or an equality of cut states.
public export
record NativePacketExchange
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String}
  (oldRun : Transitions first oldEnd) (newRun : Transitions first newEnd)
  (root : Nat) (comp : Component Bool (\_ => Unit) Unit String) where
  constructor MkNativePacketExchange
  exchangeOldStates : Nat -> SystemState Nat Bool (\_ => Unit) Unit String
  exchangeNewStates : Nat -> SystemState Nat Bool (\_ => Unit) Unit String
  exchangePrefix : Transitions first (exchangeOldStates 0)
  exchangePrefixTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) exchangePrefix
  exchangeOldCore : CoreNativePacket exchangeOldStates
  exchangeNewCore : CoreNativePacket exchangeNewStates
  exchangeLateState : SystemState Nat Bool (\_ => Unit) Unit String
  0 exchangeLateRoot : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert root Root comp) (exchangeOldStates 5) = Just (OInsertTag, exchangeLateState)
  0 exchangeEarlyRoot : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert root Root comp) (exchangeOldStates 0) = Just (OInsertTag, exchangeNewStates 0)
  exchangeOldRest : Transitions exchangeLateState oldEnd
  exchangeNewRest : Transitions (exchangeNewStates 5) newEnd
  exchangeOldRestTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) exchangeOldRest
  exchangeNewRestTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) exchangeNewRest
  0 exchangeOldSplit : appendTransitions exchangePrefix (appendTransitions
    (assembledTrace (assembleCoreNative exchangeOldStates exchangeOldCore))
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert root Root comp) OInsertTag exchangeLateRoot)
      exchangeOldRest)) = oldRun
  0 exchangeNewSplit : appendTransitions exchangePrefix
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert root Root comp) OInsertTag exchangeEarlyRoot)
      (appendTransitions (assembledTrace (assembleCoreNative exchangeNewStates exchangeNewCore)) exchangeNewRest)) = newRun
