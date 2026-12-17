module DGamma.L2R67FrameAnchorRead

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Anchors
import DGamma.L2R7Classifier
import DGamma.L2R8NativeWords
import DGamma.L2R21Episode
import DGamma.L2R26WordBirth
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R31EpisodeScan
import DGamma.L2R32PrefixCausality
import DGamma.L2R32ReleasePhaseFrame

%default total
%unbound_implicits off

||| Read the maximum from a reached release frame, rather than reducing
||| a projected phase proof term. The query stays on the frame's literal
||| tape (ending in the actual root-only suffix).
export
0 frameAnchorRead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b : SystemState name key value world error} -> {run : Transitions a b} ->
  {roots : List (name, Component key value world error)} -> {boundary : Nat} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, seed : name) -> (comp : Component key value world error) ->
  (frame : RoutedReleasePhaseFrame name key world error value ne ke owner seed comp roots run boundary) ->
  (ordinal : Nat) -> (0 afterCut : LTE boundary ordinal) ->
  anchorOf ne ke (nativeTrailOfChain run) ordinal = Just boundary
frameAnchorRead {name} {key} {world} {error} {value} {a} {b} {roots} {boundary}
  ne ke owner seed comp frame ordinal afterCut =
  trans (cong (\run => anchorOf ne ke (nativeTrailOfChain run) ordinal) (sym (reachedSplit frame)))
    (trans (cong (\trail => anchorOf ne ke trail ordinal) (sym (nativeResearchTapeExact joined)))
      (trans (inheritedLastCutForRootRoute ne ke seed comp (stemTrail observed) (reachedRoots frame)
        (stemFinalSlot observed) ordinal (stemCutExact observed)
        (lteToLeTrue (replace {p = \slot => LTE slot ordinal} (sym (reachedCut frame)) afterCut)) (stemReleaseHit observed))
        (cong Just (trans (sym (stemCutExact observed)) (reachedCut frame)))))
  where
    0 observed : EpisodeNativeStem name key world error value ne ke comp (episodePrefixTrace (reachedEpisode frame))
    observed = scanReleasedEpisode ne ke owner comp (reachedEpisode frame)

    0 joined : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (appendTransitions (episodePrefixTrace (reachedEpisode frame)) (rootRouteTrace (reachedRoots frame)))
    joined = appendAvailability (stemTrail observed) (nativeTrailOfChain (rootRouteTrace (reachedRoots frame)))
