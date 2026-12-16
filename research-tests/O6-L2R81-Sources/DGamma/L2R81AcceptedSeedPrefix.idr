module DGamma.L2R81AcceptedSeedPrefix

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R9OrdinalScan
import DGamma.L2R10PhaseScan
import DGamma.L2R12PhaseAccepted
import DGamma.L2R14PhaseRelease
import DGamma.L2R14PhaseSeed
import DGamma.L2R73AcceptedAnchorSeed
import DGamma.L2R74QuietExtension
import DGamma.L2R74QuietOmegaConfinement
import DGamma.L2R81QuietPrefixPhaseRelease

%default total
%unbound_implicits off

||| Use the admitted seed's own accepted ordinal and actor. The release
||| guard confines it before the cut; the phase acceptance stops there.
export
0 acceptedSeedPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, pivot, final : SystemState name key value world error} ->
  {past : Transitions first pivot} -> {whole : Transitions first final} ->
  (region : QuietExtension ne ke past whole) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value whole) ->
  {entry : RootCatalogEntry name key world error value} -> (pack : AcceptedAnchorSeed ne ke full entry) ->
  (actor : name ** (LT (pred (anchorCut pack)) (transitionCount past),
    phaseReleaseCheck ne actor 0 (pred (anchorCut pack)) False (phaseEvents ne base) = True))
acceptedSeedPrefix {name} {key} {world} {error} {value} {ne} {ke} {past} region base full {entry} pack =
  case phaseSeedActor ne ke full entry (seedEntry pack) (anchorCut pack) (seedCheck pack) of
    (actor ** _ ** (_, accepted)) => (actor ** (early,
      trans (sym (quietPrefixPhaseRelease region base full actor (pred (anchorCut pack)) early)) accepted))
  where
    0 hits : List Nat
    hits = releaseOrdinalScan ne ke (catalogComponent (seedEntry pack)) full

    0 selectedMember : Elem (pred (anchorCut pack)) hits
    selectedMember = phaseFilterMember (\slot => slot < catalogOrdinal (seedEntry pack)) (pred (anchorCut pack)) hits
      (phaseMemberAtDecision (the (DecEq Nat) %search) (pred (anchorCut pack))
        (filter (\slot => slot < catalogOrdinal (seedEntry pack)) hits)
        (isElem @{the (DecEq Nat) %search} (pred (anchorCut pack)) (filter (\slot => slot < catalogOrdinal (seedEntry pack)) hits)) Refl
        (fst (snd (snd (phaseSeedAcceptedParts ne ke full entry (seedEntry pack) (anchorCut pack) (seedCheck pack))))))

    0 early : LT (pred (anchorCut pack)) (transitionCount past)
    early = quietOmegaConfinement region full (catalogComponent (seedEntry pack)) (pred (anchorCut pack)) selectedMember
