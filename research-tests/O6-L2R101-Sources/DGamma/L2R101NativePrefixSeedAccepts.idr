module DGamma.L2R101NativePrefixSeedAccepts

import Prelude.Interfaces
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R9OrdinalScan
import DGamma.L2R10PhaseScan
import DGamma.L2R10ReleaseAgreement
import DGamma.L2R12PhaseAccepted
import DGamma.L2R74QuietExtension
import DGamma.L2R74QuietPrefixReleaseScan
import DGamma.L2R101NativeQuietOmega
import DGamma.L2R82KeyForcedAtMember
import DGamma.L2R82QuietPrefixPhaseGuard

%default total
%unbound_implicits off

||| Rebuild all four tests of the full scanner from the actual seed's
||| prefix hit and event guard. Omega transport uses the direct native
||| no-emission proof, without the legacy barrier import chain.
export
0 nativePrefixSeedAccepts : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, cut, final : SystemState name key value world error} ->
  {past : Transitions first cut} -> {run : Transitions first final} ->
  (region : QuietExtension ne ke past run) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (query, seed : RootCatalogEntry name key world error value) -> (anchor : Nat) ->
  (0 born : Elem seed (scanRootCatalog 0 whole)) -> (0 eligible : (catalogOrdinal seed <= catalogOrdinal query) = True) ->
  (0 bounded : Elem (pred anchor) (scanReleaseOrdinals ne ke (catalogComponent seed) 0 (catalogOrdinal seed) base)) ->
  (0 omega : Elem (pred anchor) (filter (\n => n < catalogOrdinal seed) (releaseOrdinalScan ne ke (catalogComponent seed) base))) ->
  (0 early : LT (pred anchor) (transitionCount past)) ->
  (0 prefixAccepts : maybe False (\event => maybe False
    (\actor => phaseReleaseCheck ne actor 0 (pred anchor) False (phaseEvents ne base)) (fst event))
    (head' (drop (pred anchor) (phaseEvents ne base))) = True) ->
  phaseAnchorSeedCheck ne ke whole query anchor seed = True
nativePrefixSeedAccepts {ne} {ke} region base whole query seed anchor born eligible bounded omega early prefixAccepts =
  cong2 (\a, b => a && b) eligible (cong2 (\a, b => a && b) keyed
    (cong2 (\a, b => a && b) omegaAccepted
      (trans (quietPrefixPhaseGuard region base whole (pred anchor) early) prefixAccepts)))
  where
    0 nonempty : (hits : List Nat) -> (0 member : Elem (pred anchor) hits) -> not (null hits) = True
    nonempty [] member = absurd member
    nonempty (_ :: _) member = Refl

    0 keyed : keyForcedOrdinal ne ke whole (catalogOrdinal seed) = True
    keyed = trans (keyForcedAtMember ne ke whole seed born)
      (trans (cong (not . null) (quietPrefixReleaseScan region base whole (catalogComponent seed) 0 (catalogOrdinal seed)))
        (nonempty (scanReleaseOrdinals ne ke (catalogComponent seed) 0 (catalogOrdinal seed) base) bounded))

    0 omegaAccepted : elemDec @{the (DecEq Nat) %search} (pred anchor)
      (filter (\n => n < catalogOrdinal seed) (releaseOrdinalScan ne ke (catalogComponent seed) whole)) = True
    omegaAccepted = trans (cong
      (\hits => elemDec @{the (DecEq Nat) %search} (pred anchor) (filter (\n => n < catalogOrdinal seed) hits))
      (nativeQuietOmega region base whole (catalogComponent seed)))
      (releasePresentAtBool (the (DecEq Nat) %search) (pred anchor)
        (filter (\n => n < catalogOrdinal seed) (releaseOrdinalScan ne ke (catalogComponent seed) base))
        (elemDec @{the (DecEq Nat) %search} (pred anchor)
          (filter (\n => n < catalogOrdinal seed) (releaseOrdinalScan ne ke (catalogComponent seed) base))) Refl omega)
