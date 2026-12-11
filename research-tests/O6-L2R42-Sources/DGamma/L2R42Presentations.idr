module DGamma.L2R42Presentations

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.Interfaces
import Prelude.EqOrd
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R2SmallStates
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18HistoryCut
import DGamma.L2R21Episode
import DGamma.L2R23ChainWord
import DGamma.L2R26WordBirth
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R28InternalSchedules
import DGamma.L2R29LinkedSiblingRun
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R30ThreeReleased
import DGamma.L2R31QuietPrefix
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R32RawWhole
import DGamma.L2R32RosterStem
import DGamma.L2R41ReleaseScript
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.L2R41ReleaseTriple
import DGamma.L2R42Synthesis
import DGamma.L2R42NormalWord
import DGamma.L2R42Anchor
import DGamma.L2R42Normalize
import DGamma.L2R42NormalizeTriple
import DGamma.L2R42PhaseTriple
import DGamma.L2R42Distinct
import DGamma.L2R42RosterOrder
import Data.Bool
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The full native forced family, terminal root phases and whole-tape
||| distance zero at cut 13 of the result actually returned on R30.
export
0 originalNormalizedPhasesAt13 :
  QuietPrefixReachedPhases Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    [(4, anchorComponent True), (5, anchorComponent False)]
    (appendTransitions (ownerRosterTape rawThreeRosterStem) (releaseRouteTrace (reorderedRoute (nativeReturn normalizedOriginalTriple)))) 13
originalNormalizedPhasesAt13 = replace
  {p = QuietPrefixReachedPhases Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    [(4, anchorComponent True), (5, anchorComponent False)]
    (appendTransitions (ownerRosterTape rawThreeRosterStem) (releaseRouteTrace (reorderedRoute (nativeReturn normalizedOriginalTriple))))}
  (trans (cong (transitionCount (ownerRosterTape rawThreeRosterStem) +)
    (sym (releaseOrderLength (anchoredReleaseScript 1 (computedWord normalizedOriginalTriple))))) Refl)
  (normalizedPhases normalizedOriginalTriple)

||| Read the actual S picker on the reversed presentation: actor 1
||| occurs after 3 and 2, which remain in that order before ranking.
export
0 reversedTripleAnchorPick : pickRelease (fst fixtureDictionaries) 1 [3,2,1] = Yes ([3,2] ** PickSkip 3 (PickSkip 2 PickFront))
reversedTripleAnchorPick = pickReleasePastHead (fst fixtureDictionaries) 1 3 [2,1] [2] (PickSkip 2 PickFront) notThree
  (pickReleasePastHead (fst fixtureDictionaries) 1 2 [1] [] PickFront notTwo (pickReleaseAtHead (fst fixtureDictionaries) 1 []))
  where
    0 notThree : Not (the Nat 1 = 3)
    notThree Refl impossible
    0 notTwo : Not (the Nat 1 = 2)
    notTwo Refl impossible

||| Run the same normalizer on R41's actually returned [3,2,1] route
||| and its own transported roster. The source lookup check runs anew.
export
0 reversedTripleNormalSuccess : IsJust (normalizeAnchoredRelease
  (fst fixtureDictionaries) (snd fixtureDictionaries) 0 1 4 (anchorComponent True) () (registry (tripleCut 2))
  rawThreeRosterStem (reorderedRoute actualTripleReversed) (reorderedRoster actualTripleReversed)
  tripleReleaseSourceValid rawBeforeRosterQuiet)
reversedTripleNormalSuccess = replace
  {p = \decision => IsJust (applyAnchoredWordCandidate
    (fst fixtureDictionaries) (snd fixtureDictionaries) 0 1 4 (anchorComponent True) () (registry (tripleCut 2))
    rawThreeRosterStem (reorderedRoute actualTripleReversed) (reorderedRoster actualTripleReversed)
    tripleReleaseSourceValid rawBeforeRosterQuiet decision)}
  (sym (anchorPlanOnPick (fst fixtureDictionaries) 1 [3,2,1] [3,2] (PickSkip 3 (PickSkip 2 PickFront)) reversedTripleAnchorPick)) ItIsJust

||| The second normalized value comes from the same executable word
||| plan/key search applied to the genuine R41 output, not a crafted BA.
public export
0 normalizedReversedTriple : AnchoredNativeRelease {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
  (fst fixtureDictionaries) (snd fixtureDictionaries) 0 1 4 (anchorComponent True)
  {ambient = ()} {source = registry (tripleCut 2)} {before = [3,2,1]} {roots = [(5, anchorComponent False)]}
  {initial = registeredState 0} {oldEnd = destination actualTripleReversed}
  (ownerRosterTape rawThreeRosterStem) (reorderedRoute actualTripleReversed)
normalizedReversedTriple = fromJust (normalizeAnchoredRelease
  (fst fixtureDictionaries) (snd fixtureDictionaries) 0 1 4 (anchorComponent True) () (registry (tripleCut 2))
  rawThreeRosterStem (reorderedRoute actualTripleReversed) (reorderedRoster actualTripleReversed)
  tripleReleaseSourceValid rawBeforeRosterQuiet) @{reversedTripleNormalSuccess}

||| Compare the actual fields of the two returned normal forms using
||| their distinct source rosters and independently checked inclusions.
export
0 normalizedTripleWordAgreement :
  rankedActors (rankedPeers (computedWord normalizedOriginalTriple)) ++ [1] =
  rankedActors (rankedPeers (computedWord normalizedReversedTriple)) ++ [1]
normalizedTripleWordAgreement = anchoredPlansSameWord 1
  (computedWord normalizedOriginalTriple) (computedWord normalizedReversedTriple)
  (rosterDistinctWord originalTripleRoster) (rosterDistinctWord (reorderedRoster actualTripleReversed))
  intoReversal intoOriginal
  where
    0 intoReversal : (item : Nat) -> (0 present : Elem item [1,2,3]) -> Elem item [3,2,1]
    intoReversal _ Here = There (There Here)
    intoReversal _ (There Here) = There Here
    intoReversal _ (There (There Here)) = Here
    intoReversal _ (There (There (There absent))) = absurd absent
    0 intoOriginal : (item : Nat) -> (0 present : Elem item [3,2,1]) -> Elem item [1,2,3]
    intoOriginal _ Here = There (There Here)
    intoOriginal _ (There Here) = There Here
    intoOriginal _ (There (There Here)) = Here
    intoOriginal _ (There (There (There absent))) = absurd absent

||| The exact second returned path has its own reached forced family,
||| terminal phases, and whole distance zero at the same physical cut.
export
0 reversedNormalizedPhasesAt13 :
  QuietPrefixReachedPhases Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    [(4, anchorComponent True), (5, anchorComponent False)]
    (appendTransitions (ownerRosterTape rawThreeRosterStem) (releaseRouteTrace (reorderedRoute (nativeReturn normalizedReversedTriple)))) 13
reversedNormalizedPhasesAt13 = replace
  {p = QuietPrefixReachedPhases Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    [(4, anchorComponent True), (5, anchorComponent False)]
    (appendTransitions (ownerRosterTape rawThreeRosterStem) (releaseRouteTrace (reorderedRoute (nativeReturn normalizedReversedTriple))))}
  (trans (cong (transitionCount (ownerRosterTape rawThreeRosterStem) +)
    (sym (releaseOrderLength (anchoredReleaseScript 1 (computedWord normalizedReversedTriple))))) Refl)
  (normalizedPhases normalizedReversedTriple)

||| Evaluate both independent word-layer normalizations. This reads the
||| actually computed Maybe values, without unfolding native replays.
export
0 computedTriplePlannerWords :
  (map (\word => rankedActors (rankedPeers word) ++ [the Nat 1]) (planAnchoredRelease (fst fixtureDictionaries) 1 [1,2,3]) = Just [2,3,1],
   map (\word => rankedActors (rankedPeers word) ++ [the Nat 1]) (planAnchoredRelease (fst fixtureDictionaries) 1 [3,2,1]) = Just [2,3,1])
computedTriplePlannerWords =
  (trans (cong (map (\word => rankedActors (rankedPeers word) ++ [the Nat 1]))
    (anchorPlanOnPick (fst fixtureDictionaries) 1 [1,2,3] [2,3] PickFront (pickReleaseAtHead (fst fixtureDictionaries) 1 [2,3]))) Refl,
   trans (cong (map (\word => rankedActors (rankedPeers word) ++ [the Nat 1]))
    (anchorPlanOnPick (fst fixtureDictionaries) 1 [3,2,1] [3,2] (PickSkip 3 (PickSkip 2 PickFront)) reversedTripleAnchorPick)) Refl)

||| Compare the two real returned root spines and endpoints by the
||| previously authenticated R30/R41 input comparison. The first list
||| element is the ordered snapshot of the actual release boundary.
export
0 normalizedTripleOrderedObservations :
  (rootSuffixSnapshots (releaseRootSuffix (reorderedRoute (nativeReturn normalizedOriginalTriple))) =
   rootSuffixSnapshots (releaseRootSuffix (reorderedRoute (nativeReturn normalizedReversedTriple))),
   runtimeSnapshot (destination (nativeReturn normalizedOriginalTriple)) =
   runtimeSnapshot (destination (nativeReturn normalizedReversedTriple)))
normalizedTripleOrderedObservations =
  (trans (sym (normalizedRootSnapshots normalizedOriginalTriple))
    (trans actualReversedRootPhaseAgrees (normalizedRootSnapshots normalizedReversedTriple)),
   trans (sym (snd (normalizedObservations normalizedOriginalTriple)))
    (trans (snd actualTripleReleaseObservations) (snd (normalizedObservations normalizedReversedTriple))))

||| Reverse a literal external matching without reclassifying any step.
export
0 reverseExternalMatching : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {0 lStart, lEnd, rStart, rEnd : SystemState name key value world error} ->
  {left : Transitions lStart lEnd} -> {right : Transitions rStart rEnd} ->
  SameExternalOrchestration {name} {key} {world} {error} {value} ne left right ->
  SameExternalOrchestration {name} {key} {world} {error} {value} ne right left
reverseExternalMatching SameExternalOrchestrationEnd = SameExternalOrchestrationEnd
reverseExternalMatching (SkipLeftInternal edge rest internal matching) =
  SkipRightInternal edge rest internal (reverseExternalMatching matching)
reverseExternalMatching (SkipRightInternal edge rest internal matching) =
  SkipLeftInternal edge rest internal (reverseExternalMatching matching)
reverseExternalMatching (MatchExternalInput input left tailL externalL right tailR externalR eqL eqR matching) =
  MatchExternalInput input right tailR externalR left tailL externalL eqR eqL (reverseExternalMatching matching)

||| The whole real returns see the same literal root inputs, including
||| the common owner stem. No runtime-state/certificate equality is used.
export
0 normalizedTripleLiteralInputs : SameExternalOrchestration (fst fixtureDictionaries)
  (appendTransitions (ownerRosterTape rawThreeRosterStem) (releaseRouteTrace (reorderedRoute (nativeReturn normalizedOriginalTriple))))
  (appendTransitions (ownerRosterTape rawThreeRosterStem) (releaseRouteTrace (reorderedRoute (nativeReturn normalizedReversedTriple))))
normalizedTripleLiteralInputs = sameExternalOrchestrationTransitiveSpike (fst fixtureDictionaries)
  (reverseExternalMatching (fst (normalizedObservations normalizedOriginalTriple)))
  (sameExternalOrchestrationTransitiveSpike (fst fixtureDictionaries)
    (sameExternalAppendSpike (fst fixtureDictionaries)
      (sameExternalOrchestrationReflexiveSpike (fst fixtureDictionaries) (ownerRosterTape rawThreeRosterStem))
      (fst actualTripleReleaseObservations)) (fst (normalizedObservations normalizedReversedTriple)))
