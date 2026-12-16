module DGamma.L2R82PeerSeedReleaseLists

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R9OrdinalScan
import DGamma.L2R74QuietExtension
import DGamma.L2R74QuietPrefixReleaseScan
import DGamma.L2R81QuietOmegaPrefixScan
import DGamma.L2R82QuietMovedBounded

%default total
%unbound_implicits off

||| Seed observations travel from early to late at a paired slot. Both
||| lists are ordered; in the moved-row branch the bounded list is already
||| saturated on the common prefix. Its last release cut also survives.
export
0 peerSeedReleaseLists : {name, key, world, error : Type} -> {value : key -> Type} ->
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
  (scanReleaseOrdinals ne ke (catalogComponent seed) 0 (catalogOrdinal seed) right =
   scanReleaseOrdinals ne ke (catalogComponent mate) 0 (catalogOrdinal mate) left,
   releaseOrdinalScan ne ke (catalogComponent seed) right = releaseOrdinalScan ne ke (catalogComponent mate) left,
   lastReleaseCut (scanReleaseOrdinals ne ke (catalogComponent seed) 0 (catalogOrdinal seed) right) =
   lastReleaseCut (scanReleaseOrdinals ne ke (catalogComponent mate) 0 (catalogOrdinal mate) left))
peerSeedReleaseLists {ne} {ke} oldQuiet newQuiet base left right root comp seed mate (Left exact) =
  rewrite sym exact in (bounded, omega, cong lastReleaseCut bounded)
  where
    0 bounded : scanReleaseOrdinals ne ke (catalogComponent seed) 0 (catalogOrdinal seed) right =
      scanReleaseOrdinals ne ke (catalogComponent seed) 0 (catalogOrdinal seed) left
    bounded = trans (quietPrefixReleaseScan newQuiet base right (catalogComponent seed) 0 (catalogOrdinal seed))
      (sym (quietPrefixReleaseScan oldQuiet base left (catalogComponent seed) 0 (catalogOrdinal seed)))

    0 omega : releaseOrdinalScan ne ke (catalogComponent seed) right = releaseOrdinalScan ne ke (catalogComponent seed) left
    omega = trans (quietOmegaPrefixScan newQuiet base right (catalogComponent seed))
      (sym (quietOmegaPrefixScan oldQuiet base left (catalogComponent seed)))
peerSeedReleaseLists {ne} {ke} {past} oldQuiet newQuiet base left right root comp seed mate (Right (early, late)) =
  rewrite early in rewrite late in (bounded, omega, cong lastReleaseCut bounded)
  where
    0 bounded : scanReleaseOrdinals ne ke comp 0 (transitionCount past) right =
      scanReleaseOrdinals ne ke comp 0 (S (transitionCount past)) left
    bounded = quietMovedBounded oldQuiet newQuiet base left right comp

    0 omega : releaseOrdinalScan ne ke comp right = releaseOrdinalScan ne ke comp left
    omega = trans (quietOmegaPrefixScan newQuiet base right comp) (sym (quietOmegaPrefixScan oldQuiet base left comp))
