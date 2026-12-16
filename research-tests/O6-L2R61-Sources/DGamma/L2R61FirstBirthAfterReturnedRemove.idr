module DGamma.L2R61FirstBirthAfterReturnedRemove

import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R21Episode
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R31QuietPrefix
import DGamma.L2R32ReleasePhaseFrame
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R59PlaceSeedAfterRelease
import DGamma.L2R61RecoveredReleaseFrame

%default total
%unbound_implicits off

||| Earliestness of the first actual returned input comes from the real
||| last Remove's blocking declaration. No count-to-phase shortcut or
||| supplied target placement is used. A checked continuation may follow.
export
0 firstBirthAfterReturnedRemove : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} ->
  {roots : List (Nat, Component key value world error)} ->
  {initial, sourceEnd, final : SystemState Nat key value world error} -> {before : List Nat} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before sourceEnd) ->
  (actual : CanonicalReleaseReturn input) ->
  (future : Transitions (canonicalDestination input actual) final) ->
  (birth : LocatedActionOccurrence (OInsert seed Root comp) (appendTransitions (canonicalWhole input actual) future) **
    (EarliestAvailableRootBirth Nat key world error value ne ke
      (appendTransitions (canonicalWhole input actual) future) seed comp birth,
     lookupFiber {name = Nat} {key} {world} {error} {value} @{ne} seed (registry (actionBeforeState birth)) = Nothing,
     locatedActionOrdinal birth = transitionCount (ownerRosterTape stem) + length (canonicalWord input actual)))
firstBirthAfterReturnedRemove {key} {world} {error} {value} {ne} {ke} {owner} {seed} {comp} {initial} {stem} input actual future =
  case recoveredReleaseFrame input actual of
    MkRoutedReleasePhaseFrame cut episode rootTail split count =>
      case placeSeedAfterRelease ne ke owner seed comp episode rootTail future of
        (birth ** (earliest, fresh, atCut)) => replace {p = Result} split (birth ** (earliest, fresh, trans atCut count))
  where
    0 Result : Transitions initial (canonicalDestination input actual) -> Type
    Result base =
      (birth : LocatedActionOccurrence (OInsert seed Root comp) (appendTransitions base future) **
        (EarliestAvailableRootBirth Nat key world error value ne ke (appendTransitions base future) seed comp birth,
         lookupFiber {name = Nat} {key} {world} {error} {value} @{ne} seed (registry (actionBeforeState birth)) = Nothing,
         locatedActionOrdinal birth = transitionCount (ownerRosterTape stem) + length (canonicalWord input actual)))
