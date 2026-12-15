module DGamma.L2R76AssessFirstPrimitiveRemove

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
import DGamma.L2R75CheckedReplay
import DGamma.L2R75NativeRequests
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R76RemovePairPrefix
import Data.Vect
import DGamma.Coeffects
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R18NativePassage
import DGamma.L2R18PhaseLexMove
import DGamma.L2R74NativeCatalogLex
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R75PrimitivePacketLeg
import DGamma.L2R76FirstRemoveEndpoints
import DGamma.L2R76FirstRemoveExternal
import DGamma.L2R76FirstRemoveGeometry
import Data.List.Elem
import DGamma.L2R6ForcedScan
import DGamma.L2R10PhaseScan
import DGamma.L2R73AcceptedAnchorSeed
import DGamma.L2R73CertifiedSeedPhase
import DGamma.L2R75MixedPacketRefusal
import DGamma.L2R75TapePhaseEvidence
import DGamma.L2R75TryMixedPacket
import DGamma.L2R76AssessRemovePhases
import DGamma.L2R76FirstPrimitiveRemoveLeg
import DGamma.L2R76ReadNativeCatalogLex

%default total
%unbound_implicits off

||| Attempt only the first Remove crossing of the actual restoration.
||| Separate operational refusal, exact phase refusals, and rejection by
||| the per-leg catalog checker. Only final success carries both rebuilt
||| phase families and the complete primitive leg, not a five-leg chain.
export
assessFirstPrimitiveRemove : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  Either (MixedPacketRefusal actual (FS (FS (FS FZ))))
    (middle : MixedPacketRead actual (FS (FS (FS FZ))) **
      Either (Either
        (Either (Not (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual) = True))
                (Not (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle) = True))) Unit)
        (Subset (TapePhaseEvidence (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual),
                 TapePhaseEvidence (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle))
          (\_ => PrimitivePacketLeg (originalMacroTrail actual) (mixedPacketTrail middle) root comp (ORemove 5)
            (transitionCount (passagePrefix (reachedPassage actual)) + 4))))
assessFirstPrimitiveRemove {root} actual = case tryMixedPacket actual (FS (FS (FS FZ))) of
  Left refused => Left refused
  Right middle => Right (middle ** case assessRemovePhases {actual} middle of
    Left refused => Left (Left refused)
    Right phases => case readNativeCatalogLex (fst fixtureDictionaries) (snd fixtureDictionaries)
      (originalMacroTrail actual) (mixedPacketTrail middle) root of
        Nothing => Left (Right ())
        Just lex => Right (Element phases (firstPrimitiveRemoveLeg {actual} middle lex)))
