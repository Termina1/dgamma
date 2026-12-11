module DGamma.L2R42Normalize

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R23ChainWord
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R31QuietPrefix
import DGamma.L2R32ReleasePhaseFrame
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R41ReleaseScript
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.L2R42Distinct
import DGamma.L2R42RosterOrder
import DGamma.L2R42Anchor
import DGamma.L2R42NormalWord
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The authentic already executed common stem, not a supplied target.
public export
0 ownerRosterTape : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} ->
  {initial, cut : SystemState name key value world error} ->
  OpenBeforeSiblingReleases name key world error value ne ke owner initial cut -> Transitions initial cut
ownerRosterTape stem = appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem))

||| Proof-bearing normalization of this one native deletion class. Phase
||| and observation proofs are indexed by the very route in nativeReturn.
public export
record AnchoredNativeRelease {key, world, error : Type} {value : key -> Type}
  (ne : DecEq Nat) (ke : DecEq key) (owner, anchor, seed : Nat)
  (rootComponent : Component key value world error)
  {ambient : world} {source : Registry Nat key value world error}
  {before : List Nat} {roots : List (Nat, Component key value world error)}
  {initial, oldEnd : SystemState Nat key value world error}
  (0 common : Transitions initial (MkSystemState ambient source))
  (0 original : ReleaseRoute {name = Nat} {key} {world} {error} {value} ne ke ambient source before ((seed, rootComponent) :: roots) oldEnd) where
  constructor MkAnchoredNativeRelease
  computedWord : AnchoredReleaseWord before anchor
  blockedKey : key
  0 sourceBlocker : (fiber : Fiber Nat key value world error **
    (lookupFiber {name = Nat} {key} {world} {error} {value} @{ne} anchor source = Just fiber,
     Elem blockedKey (dependencies (componentProvisions (fiberComponent fiber))),
     Elem blockedKey (dependencies (componentProvisions rootComponent))))
  nativeReturn : ReleaseReordering {name = Nat} {key} {world} {error} {value} ne ke owner {ambient} {source} {before}
    (rankedActors (rankedPeers computedWord) ++ [anchor]) {roots = (seed, rootComponent) :: roots} {oldEnd} original
  0 normalizedPhases : QuietPrefixReachedPhases Nat key world error value ne ke ((seed, rootComponent) :: roots)
    (appendTransitions common (releaseRouteTrace (reorderedRoute nativeReturn)))
    (transitionCount common + length (rankedActors (rankedPeers computedWord) ++ [anchor]))
  0 normalizedObservations :
    (SameExternalOrchestration ne (appendTransitions common (releaseRouteTrace original))
       (appendTransitions common (releaseRouteTrace (reorderedRoute nativeReturn))),
     runtimeSnapshot oldEnd = runtimeSnapshot (destination nativeReturn))
  0 normalizedRootSnapshots :
    rootSuffixSnapshots (releaseRootSuffix original) = rootSuffixSnapshots (releaseRootSuffix (reorderedRoute nativeReturn))
