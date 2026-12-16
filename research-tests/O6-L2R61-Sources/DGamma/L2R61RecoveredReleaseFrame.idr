module DGamma.L2R61RecoveredReleaseFrame

import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R32ReleasePhaseFrame
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleaseScript
import DGamma.L2R42Distinct
import DGamma.L2R42Anchor
import DGamma.L2R42Normalize
import DGamma.L2R42NormalWord
import DGamma.L2R42RosterOrder
import DGamma.L2R44CanonicalRun

%default total
%unbound_implicits off

||| Recover the actual last-Remove episode on the already returned route.
||| The held declaration is read from the return's blocker witness and
||| transported on the retained roster. No normalizer rerun, actor test,
||| or equality to the historical root-tail projection is required.
export
0 recoveredReleaseFrame : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} ->
  {roots : List (Nat, Component key value world error)} ->
  {initial, sourceEnd : SystemState Nat key value world error} -> {before : List Nat} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before sourceEnd) ->
  (actual : CanonicalReleaseReturn input) ->
  RoutedReleasePhaseFrame Nat key world error value ne ke owner seed comp roots (canonicalWhole input actual)
    (transitionCount (ownerRosterTape stem) + length (canonicalWord input actual))
recoveredReleaseFrame {ne} {ke} {owner} {seed} {comp} {ambient} {source} {stem} input (anchor ** native) =
  case sourceBlocker native of
    (fiber ** (found, heldKey, wantedKey)) =>
      frameOnReachedRelease ne ke owner anchor seed comp ambient source (rankedActors (rankedPeers (computedWord native)))
        stem (readyAtReleasePick (anchorOccurrence (computedWord native)) (sourceRoster input))
        (reorderReadyRoster (rankProgram (rankedPeers (computedWord native)))
          (remainingReadyRoster (anchorOccurrence (computedWord native)) (sourceRoster input)))
        (\seen => pickedMissingChosen (anchorOccurrence (computedWord native)) (rosterDistinctWord (sourceRoster input))
          (originalOrderMember (rankProgram (rankedPeers (computedWord native))) seen))
        (blockedKey native) (replace {p = \cell => Elem (blockedKey native) (dependencies (componentProvisions (fiberComponent cell)))}
          (justInjective (trans (sym found) (leafFound (readyAtReleasePick (anchorOccurrence (computedWord native)) (sourceRoster input))))) heldKey)
        wantedKey (reorderedRoute (nativeReturn native))
