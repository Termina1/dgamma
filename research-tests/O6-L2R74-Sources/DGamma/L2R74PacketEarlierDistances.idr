module DGamma.L2R74PacketEarlierDistances

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R8NativeWords
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R31CausalAnchor
import DGamma.L2R72OriginalPacketTape
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R72RestoredPassage
import DGamma.L2R74EarlierCoordinates
import DGamma.L2R74QuietExtension
import DGamma.L2R74OldQuietExtension
import DGamma.L2R74NewQuietExtension
import DGamma.L2R74OldPacketTrail

%default total
%unbound_implicits off

||| For each actual earlier catalog row, both distances use the same
||| ordinal, anchor and complete target from the shared checked prefix.
export
0 packetEarlierDistances :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (row : RootCatalogEntry Nat Bool Unit String (\_ => Unit)) ->
  (0 before : Elem row (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)))) ->
  rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (oldPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) (catalogOrdinal row) =
  rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) (catalogOrdinal row)
packetEarlierDistances {first} actual@(MkRestoredPassage oldStates newStates passage Refl _ _ _) row before =
  trans (unchanged (oldQuietExtension actual) (oldPacketTrail oldStates newStates passage))
    (sym (unchanged (newQuietExtension actual) (restoredPacketTrail oldStates newStates passage)))
  where
    0 unchanged : {final : SystemState Nat Bool (\_ => Unit) Unit String} ->
      {whole : Transitions first final} ->
      (region : QuietExtension (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefix passage) whole) ->
      (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) whole) ->
      rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) trail (catalogOrdinal row) =
      rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefixTrail passage) (catalogOrdinal row)
    unchanged region trail = case earlierCoordinates region (passagePrefixTrail passage) trail (catalogComponent row) (catalogOrdinal row)
      (catalogBirthBeforeEnd (passagePrefixTrail passage) row before) of
        (_, sameAnchor, sameTarget) => observe (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefixTrail passage) (catalogOrdinal row)) Refl sameAnchor sameTarget
      where
        0 observe : (seen : Maybe Nat) ->
          (0 baseEq : anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefixTrail passage) (catalogOrdinal row) = seen) ->
          (0 match : anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) trail (catalogOrdinal row) =
            anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefixTrail passage) (catalogOrdinal row)) ->
          (0 targetEq : targetPosition (fst fixtureDictionaries) (snd fixtureDictionaries) trail (catalogOrdinal row) =
            targetPosition (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefixTrail passage) (catalogOrdinal row)) ->
          rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) trail (catalogOrdinal row) =
          rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefixTrail passage) (catalogOrdinal row)
        observe Nothing baseEq match targetEq = rewrite trans match baseEq in rewrite baseEq in Refl
        observe (Just _) baseEq match targetEq = rewrite trans match baseEq in rewrite baseEq in cong (minus (catalogOrdinal row)) targetEq
