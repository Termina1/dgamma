module DGamma.L2R100RunNativeRelocation

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketSpineFailure
import DGamma.L2R94SlotInput
import DGamma.L2R95TransferRegistryAcceptance
import DGamma.L2R99RunScreenedNativeRelocation
import DGamma.L2R99ScreenedNativeRelocation
import DGamma.L2R100ComposeRelocation
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape
import DGamma.L2R100OriginalSuffixGrammar
import DGamma.L2R100OriginalSuffixRefusal
import DGamma.L2R100PacketAtScreen
import DGamma.L2R100ReadOriginalSuffixGrammar
import DGamma.L2R100RelocatedTape
import DGamma.L2R100ReplayOriginalGrammar
import DGamma.L2R100ReplayedSuffix

%default total
%unbound_implicits off

||| Run the R99 path once. Its literal refusal and the first unsupported
||| original post-birth request have disjoint result arms. The successful
||| arm materializes the one packet and interprets only the admitted tail.
export
runNativeRelocation : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 tape : Transitions a z} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) tape) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) ->
  (0 prior : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (beforeActionOccurrence birth)) ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  (0 initialValid : registryWellFormed @{initialName} @{initialKey} a = True) ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit)
    (fst (packetEdgeDictionaries (locatedTransition birth))) (snd (packetEdgeDictionaries (locatedTransition birth))) tape) ->
  Either (Either (PacketSpineFailure (Just ChildBirth) (cutSuffix cut)) (OriginalSuffixRefusal (afterActionOccurrence birth)))
    (Subset (RelocatedTape birth cut) (\_ =>
      DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit) (fst (packetEdgeDictionaries (locatedTransition birth)))
        (snd (packetEdgeDictionaries (locatedTransition birth))) comp ordinal prior = True))
runNativeRelocation {root} {comp} birth {ordinal} cut prior {initialName} {initialKey} initialValid unique =
  case runScreenedNativeRelocation birth cut prior {initialName} {initialKey} initialValid unique of
    Left refusal => Left (Left refusal)
    Right screened => case readOriginalSuffixGrammar (afterActionOccurrence birth) of
      Left refusal => Left (Right refusal)
      Right grammar => case packetAtScreen {root} {moving = comp} screened of
        (child ** Element packet positive) => Right (Element
          (composeRelocation birth cut child packet
            (replayOriginalGrammar grammar (removalState (physicalPacket packet)) (removalSnapshot (physicalPacket packet))
              (\ne, ke => transferRegistryAcceptance
                (fst (packetEdgeDictionaries (locatedTransition birth))) ne
                (snd (packetEdgeDictionaries (locatedTransition birth))) ke
                (removalState (physicalPacket packet)) (removalValid (physicalPacket packet))))) positive)
