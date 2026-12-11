module DGamma.L2R42NormalLaws

import Builtin
import Prelude.Basics
import Prelude.Types
import Control.Relation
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
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R41ReleaseScript
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.L2R42Synthesis
import DGamma.L2R42Distinct
import DGamma.L2R42RosterOrder
import DGamma.L2R42NormalWord
import DGamma.L2R42Anchor
import DGamma.L2R42Normalize
import DGamma.L2R42PhaseTriple
import DGamma.L2R42Presentations
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The two stored root spines use the same literal ordered inputs. No
||| replay or equality of their states is needed for this correspondence.
export
0 fixedRootInputsMatch : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {roots : List (name, Component key value world error)} ->
  {lStart, lEnd, rStart, rEnd : SystemState name key value world error} ->
  (left : RootRoute {name} {key} {world} {error} {value} ne ke roots lStart lEnd) ->
  (right : RootRoute {name} {key} {world} {error} {value} ne ke roots rStart rEnd) ->
  SameExternalOrchestration {name} {key} {world} {error} {value} ne (rootRouteTrace left) (rootRouteTrace right)
fixedRootInputsMatch ne ke RootsDone RootsDone = SameExternalOrchestrationEnd
fixedRootInputsMatch ne ke (RootStep root comp checkedL tailL) (RootStep _ _ checkedR tailR) =
  MatchExternalInput (OInsert root Root comp)
    (Fired ne ke (OInsert root Root comp) OInsertTag checkedL) (rootRouteTrace tailL) (RootInsertStep Refl)
    (Fired ne ke (OInsert root Root comp) OInsertTag checkedR) (rootRouteTrace tailR) (RootInsertStep Refl)
    Refl Refl (fixedRootInputsMatch ne ke tailL tailR)

||| Read the actual root tail, proving every skipped physical Remove
||| internal using the very ready leaf at its source registry.
export
0 stripReadyReleaseInputs : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner : name) -> (ambient : world) ->
  (source : Registry name key value world error) -> {children : List name} ->
  {roots : List (name, Component key value world error)} -> {final : SystemState name key value world error} ->
  (run : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children roots final) ->
  LeafRoster {name} {key} {world} {error} {value} ne owner source children ->
  (cut : SystemState name key value world error **
    rootRun : RootRoute {name} {key} {world} {error} {value} ne ke roots cut final **
    SameExternalOrchestration {name} {key} {world} {error} {value} ne (releaseRouteTrace run) (rootRouteTrace rootRun))
stripReadyReleaseInputs ne ke owner ambient source (ReleasesDone reached) LeafRosterEnd =
  (MkSystemState ambient source ** reached ** sameExternalOrchestrationReflexiveSpike ne (rootRouteTrace reached))
stripReadyReleaseInputs {name} {key} {world} {error} {value} ne ke owner ambient source
    (ReleaseStep child checked tail) (LeafRosterMore ready absent others) =
  case stripReadyReleaseInputs ne ke owner ambient (deleteBinding @{ne} child source) tail
    (rosterAfterDelete ne owner child source absent others) of
    (cut ** rootRun ** witness) => (cut ** rootRun ** SkipLeftInternal remove (releaseRouteTrace tail) excluded witness)
  where
    0 remove : Transition (MkSystemState {name} {key} {world} {error} {value} ambient source)
      (MkSystemState ambient (deleteBinding @{ne} child source))
    remove = Fired ne ke (ORemove child) ORemoveTag checked
    0 oppositeRole : (0 clash : ChildOf owner = Root) -> Void
    oppositeRole Refl impossible
    0 excluded : RootOrchestrationStep ne remove -> Void
    excluded (RootInsertStep label) = case label of Refl impossible
    excluded (RootRetireStep _ _ _ label) = case label of Refl impossible
    excluded (RootRemoveStep fiber physical role label) = case label of
      Refl => oppositeRole (trans (sym (leafParent ready))
        (trans (cong fiberParent (justInjective (trans (sym (leafFound ready)) physical))) role))

||| Literal external inputs for independently supplied checked release
||| paths, derived from both source rosters and their fixed same root list.
export
0 readyReleaseInputsMatch : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner : name) -> (ambient : world) ->
  (source : Registry name key value world error) -> {leftWord, rightWord : List name} ->
  {roots : List (name, Component key value world error)} -> {leftEnd, rightEnd : SystemState name key value world error} ->
  (left : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source leftWord roots leftEnd) ->
  (right : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source rightWord roots rightEnd) ->
  LeafRoster {name} {key} {world} {error} {value} ne owner source leftWord ->
  LeafRoster {name} {key} {world} {error} {value} ne owner source rightWord ->
  SameExternalOrchestration {name} {key} {world} {error} {value} ne (releaseRouteTrace left) (releaseRouteTrace right)
readyReleaseInputsMatch ne ke owner ambient source left right readyL readyR =
  case (stripReadyReleaseInputs ne ke owner ambient source left readyL,
        stripReadyReleaseInputs ne ke owner ambient source right readyR) of
    ((_ ** rootsL ** derivedL), (_ ** rootsR ** derivedR)) =>
      sameExternalOrchestrationTransitiveSpike ne derivedL
        (sameExternalOrchestrationTransitiveSpike ne (fixedRootInputsMatch ne ke rootsL rootsR) (reverseExternalMatching derivedR))

||| Common observational normal form on the fixed-anchor, equal distinct
||| ready-sibling class. No word program or exterior relation is assumed.
||| Hypotheses keep the same physical source and ordered root declarations.
export
0 sharedAnchoredResults : {key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq Nat) -> (ke : DecEq key) -> (owner, anchor, seed : Nat) ->
  (comp : Component key value world error) -> (ambient : world) -> (source : Registry Nat key value world error) ->
  (leftWord, rightWord : List Nat) -> {roots : List (Nat, Component key value world error)} ->
  {initial, leftEnd, rightEnd : SystemState Nat key value world error} ->
  (common : Transitions initial (MkSystemState ambient source)) ->
  (left : ReleaseRoute {name = Nat} {key} {world} {error} {value} ne ke ambient source leftWord ((seed, comp) :: roots) leftEnd) ->
  (right : ReleaseRoute {name = Nat} {key} {world} {error} {value} ne ke ambient source rightWord ((seed, comp) :: roots) rightEnd) ->
  (leftReady : LeafRoster {name = Nat} {key} {world} {error} {value} ne owner source leftWord) ->
  (rightReady : LeafRoster {name = Nat} {key} {world} {error} {value} ne owner source rightWord) ->
  (0 intoRight : (item : Nat) -> (0 present : Elem item leftWord) -> Elem item rightWord) ->
  (0 intoLeft : (item : Nat) -> (0 present : Elem item rightWord) -> Elem item leftWord) ->
  (0 valid : registryWellFormed {name = Nat} {key} {world} {error} {value} @{ne} @{ke} (MkSystemState ambient source) = True) ->
  (leftResult : AnchoredNativeRelease {key} {world} {error} {value} ne ke owner anchor seed comp
    {ambient} {source} {before = leftWord} {roots} {initial} {oldEnd = leftEnd} common left) ->
  (rightResult : AnchoredNativeRelease {key} {world} {error} {value} ne ke owner anchor seed comp
    {ambient} {source} {before = rightWord} {roots} {initial} {oldEnd = rightEnd} common right) ->
  (rankedActors (rankedPeers (computedWord leftResult)) ++ [anchor] = rankedActors (rankedPeers (computedWord rightResult)) ++ [anchor],
   rootSuffixSnapshots (releaseRootSuffix (reorderedRoute (nativeReturn leftResult))) =
   rootSuffixSnapshots (releaseRootSuffix (reorderedRoute (nativeReturn rightResult))),
   SameExternalOrchestration ne (appendTransitions common (releaseRouteTrace (reorderedRoute (nativeReturn leftResult))))
     (appendTransitions common (releaseRouteTrace (reorderedRoute (nativeReturn rightResult)))))
sharedAnchoredResults ne ke owner anchor seed comp ambient source leftWord rightWord common left right leftReady rightReady
    intoRight intoLeft valid leftResult rightResult =
  case planReleaseComplete ne leftWord rightWord (rosterDistinctWord leftReady) (rosterDistinctWord rightReady) intoRight intoLeft of
    (move ** _) =>
      (anchoredPlansSameWord anchor (computedWord leftResult) (computedWord rightResult)
         (rosterDistinctWord leftReady) (rosterDistinctWord rightReady) intoRight intoLeft,
       trans (sym (normalizedRootSnapshots leftResult))
         (trans (reorderedRootPhase ne ke owner ambient source move left right leftReady valid) (normalizedRootSnapshots rightResult)),
       sameExternalOrchestrationTransitiveSpike ne (reverseExternalMatching (fst (normalizedObservations leftResult)))
         (sameExternalOrchestrationTransitiveSpike ne
           (sameExternalAppendSpike ne (sameExternalOrchestrationReflexiveSpike ne common)
             (readyReleaseInputsMatch ne ke owner ambient source left right leftReady rightReady))
           (fst (normalizedObservations rightResult))))

||| The real anchored word planner does not reject a witnessed present
||| actor. The independently decidable pick is the only selection step.
export
0 anchorPlanWhenPresent : (ne : DecEq Nat) -> (anchor : Nat) -> (before : List Nat) ->
  (0 present : Elem anchor before) -> IsJust (planAnchoredRelease ne anchor before)
anchorPlanWhenPresent ne anchor before present = case observeReleaseValue (pickRelease ne anchor before) of
  (No absent ** _) => void (absent (pickFromMember before present))
  (Yes (remaining ** selected) ** observed) =>
    replace {p = IsJust} (sym (anchorPlanOnPick ne anchor before remaining selected observed)) ItIsJust

||| The finite intersection succeeds on any actual common provision;
||| it may return the earlier suitable key, not the proof's chosen key.
export
0 sharedProvisionWhenPresent : {key : Type} -> (ke : DecEq key) -> (held, root : List key) -> (shared : key) ->
  (0 inHeld : Elem shared held) -> (0 inRoot : Elem shared root) -> IsJust (findSharedProvision ke held root)
sharedProvisionWhenPresent ke [] root shared inHeld _ = absurd inHeld
sharedProvisionWhenPresent {key} ke (first :: tail) root shared inHeld inRoot =
  checkedHead (isElem @{ke} first root) Refl shared inHeld inRoot
  where
    0 checkedTail : (observed : Maybe (Subset key (\item => (Elem item tail, Elem item root)))) ->
      (0 found : findSharedProvision ke tail root = observed) ->
      (0 firstNo : Not (Elem first root)) -> (0 headResult : isElem @{ke} first root = No firstNo) ->
      (0 have : IsJust observed) -> IsJust (findSharedProvision ke (first :: tail) root)
    checkedTail Nothing _ _ _ have = absurd have
    checkedTail (Just (Element _ _)) found _ headResult _ = rewrite headResult in rewrite found in ItIsJust
    0 checkedHead : (observed : Dec (Elem first root)) -> (0 found : isElem @{ke} first root = observed) ->
      (item : key) -> (0 inHeld : Elem item (first :: tail)) -> (0 inRoot : Elem item root) ->
      IsJust (findSharedProvision ke (first :: tail) root)
    checkedHead (Yes _) found _ _ _ = rewrite found in ItIsJust
    checkedHead (No absent) _ _ Here inRoot = void (absent inRoot)
    checkedHead (No absent) found item (There earlier) inRoot =
      checkedTail (findSharedProvision ke tail root) Refl absent found (sharedProvisionWhenPresent ke tail root item earlier inRoot)

||| Constructive success for an eligible anchor in this restricted class.
||| The evidence describes only the original word, physical source lookup
||| and common provision; no frame, target trajectory or phase premise.
export
0 supportedNormalizerReturns : {key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq Nat) -> (ke : DecEq key) -> (owner, anchor, seed : Nat) ->
  (comp : Component key value world error) -> (ambient : world) -> (source : Registry Nat key value world error) ->
  {before : List Nat} -> {roots : List (Nat, Component key value world error)} ->
  {initial, oldEnd : SystemState Nat key value world error} ->
  (stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)) ->
  (original : ReleaseRoute {name = Nat} {key} {world} {error} {value} ne ke ambient source before ((seed, comp) :: roots) oldEnd) ->
  (roster : LeafRoster {name = Nat} {key} {world} {error} {value} ne owner source before) ->
  (0 valid : registryWellFormed {name = Nat} {key} {world} {error} {value} @{ne} @{ke} (MkSystemState ambient source) = True) ->
  (0 quietStem : All (\action => nonRemoveLabel action = True) (chainWord (ownerRosterTape stem))) ->
  (0 selected : Elem anchor before) -> (cell : Fiber Nat key value world error) ->
  (0 found : lookupFiber {name = Nat} {key} {world} {error} {value} @{ne} anchor source = Just cell) ->
  (shared : key) -> (0 inHeld : Elem shared (dependencies (componentProvisions (fiberComponent cell)))) ->
  (0 inRoot : Elem shared (dependencies (componentProvisions comp))) ->
  IsJust (normalizeAnchoredRelease ne ke owner anchor seed comp ambient source stem original roster valid quietStem)
supportedNormalizerReturns {key} {world} {error} {value} ne ke owner anchor seed comp ambient source {before}
    stem original roster valid quietStem selected cell found shared inHeld inRoot =
  chooseWord (planAnchoredRelease ne anchor before) Refl (anchorPlanWhenPresent ne anchor before selected)
  where
    0 chooseKey : (actualPlan : AnchoredReleaseWord before anchor) ->
      (sk : Maybe (Subset key (\item => (Elem item (dependencies (componentProvisions (fiberComponent cell))),
                                         Elem item (dependencies (componentProvisions comp)))))) ->
      (0 observed : findSharedProvision ke (dependencies (componentProvisions (fiberComponent cell)))
        (dependencies (componentProvisions comp)) = sk) -> (0 some : IsJust sk) ->
      IsJust (applyAnchoredWordCandidate ne ke owner anchor seed comp ambient source stem original roster valid quietStem (Just actualPlan))
    chooseKey plan Nothing _ some = absurd some
    chooseKey plan (Just (Element _ _)) observed _ = rewrite found in rewrite observed in ItIsJust
    0 chooseWord : (actualPlan : Maybe (AnchoredReleaseWord before anchor)) ->
      (0 observed : planAnchoredRelease ne anchor before = actualPlan) -> (0 some : IsJust actualPlan) ->
      IsJust (normalizeAnchoredRelease ne ke owner anchor seed comp ambient source stem original roster valid quietStem)
    chooseWord Nothing _ some = absurd some
    chooseWord (Just plan) observed _ =
      replace {p = \word => IsJust (applyAnchoredWordCandidate ne ke owner anchor seed comp ambient source stem original roster valid quietStem word)}
        (sym observed) (chooseKey plan _ Refl
          (sharedProvisionWhenPresent ke (dependencies (componentProvisions (fiberComponent cell)))
            (dependencies (componentProvisions comp)) shared inHeld inRoot))

||| Running the actual word planner again on an anchored result finds
||| a plan and leaves its observed word fixed. This is not idempotence
||| of replay objects or equality of transition proofs.
export
0 anchoredWordSecondPass : (ne : DecEq Nat) -> (anchor : Nat) -> (before : List Nat) ->
  (first : AnchoredReleaseWord before anchor) -> (0 unique : DistinctReleaseWord before) ->
  (again : AnchoredReleaseWord (rankedActors (rankedPeers first) ++ [anchor]) anchor **
    (planAnchoredRelease ne anchor (rankedActors (rankedPeers first) ++ [anchor]) = Just again,
     rankedActors (rankedPeers again) ++ [anchor] = rankedActors (rankedPeers first) ++ [anchor]))
anchoredWordSecondPass ne anchor before first unique =
  observeSecond (planAnchoredRelease ne anchor (rankedActors (rankedPeers first) ++ [anchor])) Refl
    (anchorPlanWhenPresent ne anchor (rankedActors (rankedPeers first) ++ [anchor]) (anchorAtEnd (rankedActors (rankedPeers first))))
  where
    0 anchorAtEnd : (word : List Nat) -> Elem anchor (word ++ [anchor])
    anchorAtEnd [] = Here
    anchorAtEnd (_ :: tail) = There (anchorAtEnd tail)
    0 observeSecond : (seen : Maybe (AnchoredReleaseWord (rankedActors (rankedPeers first) ++ [anchor]) anchor)) ->
      (0 observed : planAnchoredRelease ne anchor (rankedActors (rankedPeers first) ++ [anchor]) = seen) -> (0 ready : IsJust seen) ->
      (again : AnchoredReleaseWord (rankedActors (rankedPeers first) ++ [anchor]) anchor **
        (planAnchoredRelease ne anchor (rankedActors (rankedPeers first) ++ [anchor]) = Just again,
         rankedActors (rankedPeers again) ++ [anchor] = rankedActors (rankedPeers first) ++ [anchor]))
    observeSecond Nothing _ ready = absurd ready
    observeSecond (Just again) observed _ = (again ** (observed,
      anchoredPlansSameWord anchor again first (orderPreservesDistinct (anchoredReleaseScript anchor first) unique) unique
        (\_, present => originalOrderMember (anchoredReleaseScript anchor first) present)
        (\_, present => returnedOrderMember (anchoredReleaseScript anchor first) present)))
