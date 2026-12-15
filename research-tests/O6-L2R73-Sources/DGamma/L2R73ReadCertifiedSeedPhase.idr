module DGamma.L2R73ReadCertifiedSeedPhase

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R3Attached
import DGamma.L2R14PhaseSeed
import DGamma.L2R17PhaseInterval
import DGamma.L2R73CertifySeedInterval
import DGamma.L2R73SeedPhysicalRead
import DGamma.L2R73RequireAcceptedSeedRead
import DGamma.L2R73SeedReleaseHistory
import DGamma.L2R73DecodeSeedHistory
import DGamma.L2R73IntervalAtSeedOrdinal
import DGamma.L2R73CertifiedSeedPhase
import DGamma.L2R3Attached
import DGamma.L2R72NativeActionRead
import DGamma.L2R73AcceptedAnchorSeed
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| No caller-supplied release, episode, phase or core geometry. Success
||| of the anchor seed selector gives the actual C11 read, whose decoded
||| source history builds the native interval and phase on the same tape.
export
0 readCertifiedSeedPhase : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (run : Transitions first last) -> (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (entry : RootCatalogEntry name key world error value) -> (pack : AcceptedAnchorSeed ne ke trail entry) ->
  CertifiedSeedPhase pack
readCertifiedSeedPhase run ne ke trail entry pack = viaRead (requireAcceptedSeedRead run ne ke trail entry pack)
  where
    0 viaHistory : {seen : SeedPhysicalRead pack} -> SeedReleaseHistory seen -> CertifiedSeedPhase pack
    viaHistory history = certifySeedInterval ne ke trail entry pack (releaseActor history)
      (fst (intervalAtSeedOrdinal ne trail history))

    0 viaRead : SeedPhysicalRead pack -> CertifiedSeedPhase pack
    viaRead seen = viaHistory (decodeSeedHistory ne ke trail entry pack seen)
