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

||| Internal assembly after the algorithm has selected the word and read
||| a common provision from the physical source binding. The destination
||| and phase are both produced here, not passed in by the caller.
0 assembleAnchoredRelease : {key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq Nat) -> (ke : DecEq key) -> (owner, anchor, seed : Nat) ->
  (comp : Component key value world error) -> (ambient : world) -> (source : Registry Nat key value world error) ->
  {before : List Nat} -> {roots : List (Nat, Component key value world error)} ->
  {initial, oldEnd : SystemState Nat key value world error} ->
  (stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)) ->
  (original : ReleaseRoute {name = Nat} {key} {world} {error} {value} ne ke ambient source before ((seed, comp) :: roots) oldEnd) ->
  (roster : LeafRoster {name = Nat} {key} {world} {error} {value} ne owner source before) ->
  (0 valid : registryWellFormed {name = Nat} {key} {world} {error} {value} @{ne} @{ke} (MkSystemState ambient source) = True) ->
  (0 quietStem : All (\action => nonRemoveLabel action = True) (chainWord (ownerRosterTape stem))) ->
  (word : AnchoredReleaseWord before anchor) -> (fiber : Fiber Nat key value world error) ->
  (0 found : lookupFiber {name = Nat} {key} {world} {error} {value} @{ne} anchor source = Just fiber) ->
  (shared : key) -> (0 inFiber : Elem shared (dependencies (componentProvisions (fiberComponent fiber)))) ->
  (0 inRoot : Elem shared (dependencies (componentProvisions comp))) ->
  AnchoredNativeRelease {key} {world} {error} {value} ne ke owner anchor seed comp
    {ambient} {source} {before} {roots} {initial} {oldEnd} (ownerRosterTape stem) original
assembleAnchoredRelease {key} {world} {error} {value} ne ke owner anchor seed comp ambient source
    {before} {roots} {initial} {oldEnd} stem original roster valid quietStem word fiber found shared inFiber inRoot =
  MkAnchoredNativeRelease word shared (fiber ** (found, inFiber, inRoot)) returned phases observations
    (reorderedRootPhase ne ke owner ambient source (anchoredReleaseScript anchor word) original (reorderedRoute returned) roster valid)
  where
    0 held : ReadyLeaf Nat key world error value ne owner anchor source
    held = readyAtReleasePick (anchorOccurrence word) roster
    0 returned : ReleaseReordering {name = Nat} {key} {world} {error} {value} ne ke owner {ambient} {source} {before}
      (rankedActors (rankedPeers word) ++ [anchor]) {roots = (seed, comp) :: roots} {oldEnd} original
    returned = interpretReleaseOrder ne ke owner ambient source (anchoredReleaseScript anchor word) original roster valid
    0 phases : QuietPrefixReachedPhases Nat key world error value ne ke ((seed, comp) :: roots)
      (appendTransitions (ownerRosterTape stem) (releaseRouteTrace (reorderedRoute returned)))
      (transitionCount (ownerRosterTape stem) + length (rankedActors (rankedPeers word) ++ [anchor]))
    phases = quietReachedSummary ne ke owner seed comp (ownerRosterTape stem) (reorderedRoute returned)
      (frameOnReachedRelease ne ke owner anchor seed comp ambient source (rankedActors (rankedPeers word)) stem held
        (reorderReadyRoster (rankProgram (rankedPeers word)) (remainingReadyRoster (anchorOccurrence word) roster))
        (\seen => pickedMissingChosen (anchorOccurrence word) (rosterDistinctWord roster)
          (originalOrderMember (rankProgram (rankedPeers word)) seen))
        shared (replace {p = \cell => Elem shared (dependencies (componentProvisions (fiberComponent cell)))}
          (justInjective (trans (sym found) (leafFound held))) inFiber) inRoot (reorderedRoute returned)) quietStem
    0 observations :
      (SameExternalOrchestration ne (appendTransitions (ownerRosterTape stem) (releaseRouteTrace original))
        (appendTransitions (ownerRosterTape stem) (releaseRouteTrace (reorderedRoute returned))),
       runtimeSnapshot oldEnd = runtimeSnapshot (destination returned))
    observations = case chainReleaseObservations ne (actualBraidChain returned) of
      (literal, endpoint) => (sameExternalAppendSpike ne (sameExternalOrchestrationReflexiveSpike ne (ownerRosterTape stem)) literal, endpoint)

||| Consume an observed plan decision by consulting the original registry
||| and the actual held/root provision lists. No speculative route runs
||| without a witnessed blocking key.
public export
0 applyAnchoredWordCandidate : {key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq Nat) -> (ke : DecEq key) -> (owner, anchor, seed : Nat) ->
  (comp : Component key value world error) -> (ambient : world) -> (source : Registry Nat key value world error) ->
  {before : List Nat} -> {roots : List (Nat, Component key value world error)} ->
  {initial, oldEnd : SystemState Nat key value world error} ->
  (stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)) ->
  (original : ReleaseRoute {name = Nat} {key} {world} {error} {value} ne ke ambient source before ((seed, comp) :: roots) oldEnd) ->
  (roster : LeafRoster {name = Nat} {key} {world} {error} {value} ne owner source before) ->
  (0 valid : registryWellFormed {name = Nat} {key} {world} {error} {value} @{ne} @{ke} (MkSystemState ambient source) = True) ->
  (0 quietStem : All (\action => nonRemoveLabel action = True) (chainWord (ownerRosterTape stem))) ->
  Maybe (AnchoredReleaseWord before anchor) ->
  Maybe (AnchoredNativeRelease {key} {world} {error} {value} ne ke owner anchor seed comp
    {ambient} {source} {before} {roots} {initial} {oldEnd} (ownerRosterTape stem) original)
applyAnchoredWordCandidate ne ke owner anchor seed comp ambient source stem original roster valid quietStem Nothing = Nothing
applyAnchoredWordCandidate {key} {world} {error} {value} ne ke owner anchor seed comp ambient source
    {before} {roots} {initial} {oldEnd} stem original roster valid quietStem (Just word) =
  readHeld (lookupFiber {name = Nat} {key} {world} {error} {value} @{ne} anchor source) Refl
  where
    0 readHeld : (observed : Maybe (Fiber Nat key value world error)) ->
      (0 found : lookupFiber {name = Nat} {key} {world} {error} {value} @{ne} anchor source = observed) ->
      Maybe (AnchoredNativeRelease {key} {world} {error} {value} ne ke owner anchor seed comp
        {ambient} {source} {before} {roots} {initial} {oldEnd} (ownerRosterTape stem) original)
    readHeld Nothing _ = Nothing
    readHeld (Just fiber) found = case findSharedProvision ke (dependencies (componentProvisions (fiberComponent fiber)))
      (dependencies (componentProvisions comp)) of
        Nothing => Nothing
        Just (Element shared inBoth) => Just (assembleAnchoredRelease ne ke owner anchor seed comp ambient source
          stem original roster valid quietStem word fiber found shared (fst inBoth) (snd inBoth))

||| Restricted checked normalizer. The input specifies a held actor and
||| supplies the already executed quiet source stem and ready roster.
||| It supplies no order, target trace, endpoint, or desired phase.
public export
0 normalizeAnchoredRelease : {key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq Nat) -> (ke : DecEq key) -> (owner, anchor, seed : Nat) ->
  (comp : Component key value world error) -> (ambient : world) -> (source : Registry Nat key value world error) ->
  {before : List Nat} -> {roots : List (Nat, Component key value world error)} ->
  {initial, oldEnd : SystemState Nat key value world error} ->
  (stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)) ->
  (original : ReleaseRoute {name = Nat} {key} {world} {error} {value} ne ke ambient source before ((seed, comp) :: roots) oldEnd) ->
  (roster : LeafRoster {name = Nat} {key} {world} {error} {value} ne owner source before) ->
  (0 valid : registryWellFormed {name = Nat} {key} {world} {error} {value} @{ne} @{ke} (MkSystemState ambient source) = True) ->
  (0 quietStem : All (\action => nonRemoveLabel action = True) (chainWord (ownerRosterTape stem))) ->
  Maybe (AnchoredNativeRelease {key} {world} {error} {value} ne ke owner anchor seed comp
    {ambient} {source} {before} {roots} {initial} {oldEnd} (ownerRosterTape stem) original)
normalizeAnchoredRelease ne ke owner anchor seed comp ambient source {before} stem original roster valid quietStem =
  applyAnchoredWordCandidate ne ke owner anchor seed comp ambient source stem original roster valid quietStem
    (planAnchoredRelease ne anchor before)
