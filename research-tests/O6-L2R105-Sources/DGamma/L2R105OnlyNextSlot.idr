module DGamma.L2R105OnlyNextSlot

import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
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
import DGamma.L2R100ReplayedSuffix
import DGamma.L2R101CursorControls
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R104NextPhysicalOrdinal
import DGamma.L2R104ReachedChildSite
import DGamma.L2R104RelocatedUnique
import DGamma.L2R105OriginalChildSite

%default total
%unbound_implicits off

||| On the exact reached tape, any successful request forces Child5 at
||| its own cut. That unique insertion has moved from k to k+1, so the
||| next successful Root could only be at S slot. Existence is not shown.
export
0 onlyNextSlot : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 original : Transitions a z} -> {0 slot, next : Nat} ->
  {0 nameDec : DecEq Nat} -> {0 keyDec : DecEq Bool} ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit) nameDec keyDec original) ->
  (hit : RootBirthAt original slot) -> (five : FiveBeforeBirth hit) ->
  (run : RelocatedTape (rootOccurrence hit) (observedCut five)) ->
  (0 oldWord : nativeRequests (cutSuffix (observedCut five)) =
    (OInsert 5 (ChildOf 2) (relocatedChild run), OInsertTag) :: cursorControls (Just OwnerBegin)) ->
  (later : RootBirthAt (reachedWholeTape (observedCut five) run) next) -> (lf : FiveBeforeBirth later) ->
  (lr : RelocatedTape (rootOccurrence later) (observedCut lf)) ->
  (0 laterWord : nativeRequests (cutSuffix (observedCut lf)) =
    (OInsert 5 (ChildOf 2) (relocatedChild lr), OInsertTag) :: cursorControls (Just OwnerBegin)) -> next = S slot
onlyNextSlot unique hit five run oldWord later lf lr laterWord =
  case originalChildSite (rootOccurrence later) (observedCut lf) lr laterWord of
    (lc ** atLater) => case reachedChildSite (observedCut five) run of
      (rc ** atReached) =>
        trans (sym (trans (ordinalDistance lf) (rootAtSlot later)))
          (trans (cong (+ 5) (trans (sym atLater)
            (trans (uniqueInsertionPosition (relocatedUnique (rootOccurrence hit) (observedCut five) run oldWord unique)
              5 (ChildOf 2) (ChildOf 2) (relocatedChild lr) (relocatedChild run) lc rc) atReached)))
            (trans (sym (plusAssociative (predecessorOrdinal five) 1 5)) (sym (nextPhysicalOrdinal hit five))))
