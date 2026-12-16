module DGamma.L2R102RunObservedRelocation

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketSpineFailure
import DGamma.L2R94SlotInput
import DGamma.L2R99RunScreenedNativeRelocation
import DGamma.L2R99ScreenedNativeRelocation
import DGamma.L2R100OriginalSuffixGrammar
import DGamma.L2R100OriginalSuffixRefusal
import DGamma.L2R100ReadOriginalSuffixGrammar
import DGamma.L2R100RelocatedTape
import DGamma.L2R101CursorControls
import DGamma.L2R102AssembleScreenedRelocation

%default total
%unbound_implicits off

||| Keep the R99 shape refusal and the R100 original suffix refusal.
||| On success, use the grammar classified from this exact original tail.
export
runObservedRelocation : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 tape : Transitions a z} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) tape) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) ->
  (0 prior : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (beforeActionOccurrence birth)) ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  (0 initialValid : registryWellFormed @{initialName} @{initialKey} a = True) ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit)
    (fst (packetEdgeDictionaries (locatedTransition birth))) (snd (packetEdgeDictionaries (locatedTransition birth))) tape) ->
  Either (Either (PacketSpineFailure (Just ChildBirth) (cutSuffix cut)) (OriginalSuffixRefusal (afterActionOccurrence birth)))
    (Subset (RelocatedTape birth cut) (\run =>
      (DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit) (fst (packetEdgeDictionaries (locatedTransition birth)))
        (snd (packetEdgeDictionaries (locatedTransition birth))) comp ordinal prior = True,
        nativeRequests (cutSuffix cut) = (OInsert 5 (ChildOf 2) (relocatedChild run), OInsertTag) :: cursorControls (Just OwnerBegin),
        EmptyChildPayload (relocatedChild run), OriginalSuffixGrammar (afterActionOccurrence birth))))
runObservedRelocation {root} {comp} birth {ordinal} cut prior {initialName} {initialKey} initialValid unique =
  case runScreenedNativeRelocation birth cut prior {initialName} {initialKey} initialValid unique of
    Left refusal => Left (Left refusal)
    Right screened => case readOriginalSuffixGrammar (afterActionOccurrence birth) of
      Left refusal => Left (Right refusal)
      Right grammar => Right (assembleScreenedRelocation {root} {moving = comp} birth cut screened grammar)
