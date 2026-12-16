module DGamma.L2R104ContinueAfterRelocation

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape
import DGamma.L2R100ReachedWholeTape
import DGamma.L2R100RelocatedTape
import DGamma.L2R100RelocatedWholeCount
import DGamma.L2R100ReplayedSuffix
import DGamma.L2R101CursorControls
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R103PhysicalDiscoveryResult
import DGamma.L2R103DiscoverCertifiedRelocation
import DGamma.L2R104RelocatedUnique
import DGamma.L2R104ReachedChildSite
import DGamma.L2R104NextPhysicalOrdinal
import DGamma.L2R104ReachedAvailability
import DGamma.L2R104ReachedContinuation

%default total
%unbound_implicits off

||| Construct the reached witness, transfer uniqueness under the original
||| dictionaries, then run ordinary R103 discovery at the next physical
||| slot. The next guards are not inferred from the previous certificate.
export
continueAfterRelocation : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 original : Transitions a z} ->
  (slot : Nat) -> (hit : RootBirthAt original slot) -> (five : FiveBeforeBirth hit) ->
  (run : RelocatedTape (rootOccurrence hit) (observedCut five)) ->
  (0 oldWord : nativeRequests (cutSuffix (observedCut five)) =
    (OInsert 5 (ChildOf 2) (relocatedChild run), OInsertTag) :: cursorControls (Just OwnerBegin)) ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  (0 valid : registryWellFormed @{initialName} @{initialKey} a = True) ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit) initialName initialKey original) ->
  ReachedContinuation ne ke hit five run
continueAfterRelocation ne ke slot hit five run oldWord {initialName} {initialKey} valid unique =
  consume (reachedAvailability (observedCut five) run (preBirthTrail hit))
  where
    consume : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (reachedWholeTape (observedCut five) run) ->
      ReachedContinuation ne ke hit five run
    consume trail = MkReachedContinuation trail
      (relocatedWholeCount (rootOccurrence hit) (observedCut five) run)
      (DPair.fst (reachedChildSite (observedCut five) run)) (DPair.snd (reachedChildSite (observedCut five) run))
      (trans (reachedTailStarts run) (sym (nextPhysicalOrdinal hit five)))
      (discoverCertifiedRelocation ne ke (reachedWholeTape (observedCut five) run) trail (S slot)
        {initialName} {initialKey} valid (relocatedUnique (rootOccurrence hit) (observedCut five) run oldWord unique))
