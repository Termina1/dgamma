module DGamma.L2R72OriginalPacketCut

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R72PacketStates
import DGamma.L2R72PhysicalCut
import DGamma.L2R72ReplayableSuffix

%default total
%unbound_implicits off

||| Authentic old-side grammar at the proposed cut. The crossing is the
||| entire actor2/child5 packet up to the exact late Root, not a split core
||| or a claim that arbitrary old words already have this grammar.
public export
record OriginalPacketCut {first, last : SystemState Nat Bool (\_ => Unit) Unit String}
  {run : Transitions first last} (root : Nat) (comp : Component Bool (\_ => Unit) Unit String)
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) {ordinal : Nat}
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) where
  constructor MkOriginalPacketCut
  oldBorn : SystemState Nat Bool (\_ => Unit) Unit String
  oldOpened : SystemState Nat Bool (\_ => Unit) Unit String
  oldFinished : SystemState Nat Bool (\_ => Unit) Unit String
  oldRetired : SystemState Nat Bool (\_ => Unit) Unit String
  originalPacket : CoreNativePacket
    (packetStates (cutState cut) oldBorn oldOpened oldFinished oldRetired (actionBeforeState birth))
  0 exactCrossing : assembledTrace (assembleCoreNative _ originalPacket) = cutSuffix cut
  originalPrefixTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (cutPrefix cut)
  0 originalInitialValid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} first = True
  0 rootNotPacketActor : Not (root = 2)
  0 checkedLateRoot : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert root Root comp) (actionBeforeState birth) = Just (OInsertTag, actionAfterState birth)
  0 exactLateRoot : Fired {before = actionBeforeState birth} {afterState = actionAfterState birth}
    (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert root Root comp) OInsertTag checkedLateRoot = locatedTransition birth
  originalSuffixGrammar : ReplayableSuffix (fst fixtureDictionaries) (snd fixtureDictionaries) (afterActionOccurrence birth)
