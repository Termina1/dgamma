module DGamma.L2R82PeerFilteredOmega

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R9OrdinalScan
import DGamma.L2R74QuietExtension
import DGamma.L2R74QuietOmegaConfinement
import DGamma.L2R81QuietOmegaPrefixScan
import DGamma.L2R82FilterConfinedReleases

%default total
%unbound_implicits off

||| Preserve the exact filtered omega list used by phaseAnchorSeedCheck.
||| If the seed itself moves, every omega hit is strictly before both
||| birth slots, so both ordinal filters retain the complete list.
export
0 peerFilteredOmega : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, pivot, oldEnd, newEnd : SystemState name key value world error} ->
  {past : Transitions first pivot} -> {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (oldQuiet : QuietExtension ne ke past old) -> (newQuiet : QuietExtension ne ke past new) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (root : name) -> (comp : Component key value world error) ->
  (seed, mate : RootCatalogEntry name key world error value) ->
  (0 shape : Either (seed = mate)
    (seed = MkRootCatalogEntry (transitionCount past) root comp, mate = MkRootCatalogEntry (S (transitionCount past)) root comp)) ->
  filter (\slot => slot < catalogOrdinal seed) (releaseOrdinalScan ne ke (catalogComponent seed) right) =
  filter (\slot => slot < catalogOrdinal mate) (releaseOrdinalScan ne ke (catalogComponent mate) left)
peerFilteredOmega {ne} {ke} oldQuiet newQuiet base left right root comp seed mate (Left exact) =
  rewrite sym exact in cong (filter (\slot => slot < catalogOrdinal seed))
    (trans (quietOmegaPrefixScan newQuiet base right (catalogComponent seed)) (sym (quietOmegaPrefixScan oldQuiet base left (catalogComponent seed))))
peerFilteredOmega {ne} {ke} {past} oldQuiet newQuiet base left right root comp seed mate (Right (early, late)) =
  rewrite early in rewrite late in
    trans (filterConfinedReleases allRight cut cut reflexive (quietOmegaConfinement newQuiet right comp))
      (trans (trans (quietOmegaPrefixScan newQuiet base right comp) (sym (quietOmegaPrefixScan oldQuiet base left comp)))
        (sym (filterConfinedReleases allLeft cut (S cut) (lteSuccRight reflexive) (quietOmegaConfinement oldQuiet left comp))))
  where
    0 cut : Nat
    cut = transitionCount past

    0 allRight : List Nat
    allRight = releaseOrdinalScan ne ke comp right

    0 allLeft : List Nat
    allLeft = releaseOrdinalScan ne ke comp left
