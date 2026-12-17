module DGamma.AllPremiseDemo

-- R214 AB is the schedule throughout; R220 BA is its comparison only for
-- Theorem 73. Cuts count edges from the empty cut 0; edges are zero-based.
-- Thm 59  preservation         -> demoPreservation (every cut of AB)
-- Thm 61  recovery exactness   -> demoRecoveryExactness (AB cuts 2–6)
-- Cor 62  terminal recovery    -> blocked: no ClosedEpisode in AB
-- Thm 63  ordering             -> blocked: no LocatedClosedEpisode for a consumer
-- Thm 64  resolution coherence -> blocked: no ClosedEpisode in AB
-- Thm 66  progress             -> demoProgress (AB edge 5, with demoLifecycleInAB)
-- Lem 68/70 support            -> demoSupport (the quiet AB endpoint)
-- Lem 72  deletion             -> blocked: no LocatedClosedEpisode to delete
-- Thm 73(1) canonical form     -> demoCanonicalForm, demoPaperWordDeterminism
-- Thm 73(2) confluence         -> demoConfluence
--
-- demoNoClosedEpisode excludes every L-Unload boundary on AB. Its two
-- begun episodes end Active; O-Remove of an inactive child/root is not
-- L-Unload. The fixed licence also admits only empty dependency lists
-- (demoProtocolNoDependencies), so just appending more edges under that
-- protocol cannot produce the consumer/provider resolution for Thm 63.
-- Progress requires LifecycleOnly, not the full orchestration tape (which
-- begins with O-Insert); edge 5 is a nonempty lifecycle-only slice of it.

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP4Lemma70
import DGamma.CP4ProgressProof
import DGamma.CP4RecoveryReplay
import DGamma.CP5CanonicalOccurrenceCapital
import DGamma.CP5CanonicalStableRenaming
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5NativeEpisodeAlignment
import DGamma.Metatheory
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionIndependence
import DGamma.R213ProvisionSource
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R214PairRuntime
import DGamma.R220BATrajectory
import DGamma.R220IndependentRosters
import DGamma.R220NormalFormInputs
import DGamma.R220OrderFreeInputs
import DGamma.R220OrderFreeNonVacuity
import DGamma.R220PairInputCorrespondence
import DGamma.R220PaperDeterminismNonVacuity
import DGamma.R220Part1NonVacuity
import DGamma.Section3Example
import DGamma.Unified
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

public export
data PreservedCuts : {0 first, last : PairState} -> Transitions first last -> Type where
  PreservedEnd : {0 state : PairState} -> registryWellFormed @{pairNames} @{pairKeys} state = True ->
    PreservedCuts (NoTransitions {state})
  PreservedStep : {0 first, next, last : PairState} -> {0 edge : Transition first next} -> {0 tail : Transitions next last} ->
    registryWellFormed @{pairNames} @{pairKeys} first = True ->
    PreservedCuts tail -> PreservedCuts (MoreTransitions edge tail)

0 preserveCuts : {0 first, last : PairState} -> {0 tape : Transitions first last} ->
  AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys tape ->
  registryWellFormed @{pairNames} @{pairKeys} first = True -> PreservedCuts tape
preserveCuts AlignedEnd wf = PreservedEnd wf
preserveCuts {first} (AlignedStep {middle} action tag checked _ tail) wf =
  PreservedStep wf (preserveCuts tail
    (preservationTheoremProof pairNames pairKeys action first middle tag wf
      (checkedActionProjects pairNames pairKeys action first middle tag checked)))

export
0 demoPreservation : PreservedCuts pairAB
demoPreservation = preserveCuts (licensedAlignment r213PairPlan) Refl

0 insertChild : Transition (r213PairCut 3) (r213PairCut 4)
insertChild = Fired {before = r213PairCut 3} {afterState = r213PairCut 4}
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  (OInsert 5 (ChildOf 4) providerComponent) OInsertTag Refl

0 retireChild : Transition (r213PairCut 4) (r213PairCut 5)
retireChild = Fired {before = r213PairCut 4} {afterState = r213PairCut 5}
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (ORetire 5) ORetireTag Refl

0 finishParent : Transition (r213PairCut 5) (r213PairCut 6)
finishParent = Fired {before = r213PairCut 5} {afterState = r213PairCut 6}
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (LAdvance 4) LFinishTag Refl

||| From the actual L-Begin at edge 2 through the L-Finish at edge 5.
||| The installed body contains two foreign steps, not just the owner's Finish.
public export
0 demoEpisode : EpisodePrefix Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys 4
  (r213PairCut 2) (r213PairCut 6)
demoEpisode = MkEpisodePrefix (r213PairCut 3) (MkBeginStep Refl)
  (MoreTransitions insertChild (MoreTransitions retireChild (MoreTransitions finishParent NoTransitions)))
  (InstalledStep {first = r213PairCut 3} {middle = r213PairCut 4}
    (OInsert 5 (ChildOf 4) providerComponent) OInsertTag Refl _ Refl
    (InstalledStep {first = r213PairCut 4} {middle = r213PairCut 5} (ORetire 5) ORetireTag Refl _ Refl
      (InstalledStep {first = r213PairCut 5} {middle = r213PairCut 6}
        (LAdvance 4) LFinishTag Refl NoTransitions Refl (InstalledEnd Refl))))

||| The body is a contiguous piece of AB: edges 3, 4 and 5 in order.
export
0 demoBodyInAB : {0 before, after : PairState} ->
  (edge : Transition before after) -> OccursIn edge (prefixTransitions demoEpisode) -> OccursIn edge pairAB
demoBodyInAB _ OccursHere = OccursLater (OccursLater (OccursLater OccursHere))
demoBodyInAB _ (OccursLater OccursHere) = OccursLater (OccursLater (OccursLater (OccursLater OccursHere)))
demoBodyInAB _ (OccursLater (OccursLater OccursHere)) =
  OccursLater (OccursLater (OccursLater (OccursLater (OccursLater OccursHere))))
demoBodyInAB _ (OccursLater (OccursLater (OccursLater absent))) = case absent of
  OccursHere impossible
  OccursLater _ impossible

export
0 demoOpeningInAB : OccursIn (beginTransition (opening demoEpisode)) pairAB
demoOpeningInAB = OccursLater (OccursLater OccursHere)

0 demoHandle : AccumulatorHandle ToyKey ToyValue ToyRuntime
demoHandle = MkAccumulatorHandle toyEmptySpec
  (restrictOwnedPreservingOrder @{pairKeys} toyEmptySpec emptyContext)
  (pushLocalUndo @{pairKeys} toyEmptySpec id id)

public export
0 demoRestored : EffectState Nat ToyKey ToyValue ToyRuntime
demoRestored = setEffectTable @{pairNames} 4 emptyContext (projectEffectState @{pairNames} (r213PairCut 6))

0 demoHandleRuns : (origin : EffectState Nat ToyKey ToyValue ToyRuntime) ->
  accumulatorEffectMap pairNames pairKeys 4 demoHandle origin = Just (setEffectTable @{pairNames} 4 emptyContext origin)
demoHandleRuns (MkEffectState ambient tables) =
  rewrite noOwnedValues (restrictOwnedPreservingOrder @{pairKeys} toyEmptySpec (tables 4)) in
  rewrite noOwnedValues (restrictOwnedPreservingOrder @{pairKeys} toyEmptySpec
    (the (CoeffectContext ToyKey ToyValue) emptyContext)) in
  rewrite noOwnedValues (restrictOwnedPreservingOrder @{pairKeys} toyEmptySpec
    (the (CoeffectContext ToyKey ToyValue) emptyContext)) in Refl

export
0 demoRecoveryExactness : ForeignReplay Nat ToyKey ToyRuntime String ToyValue pairKeys 4
  (prefixTransitions demoEpisode) (projectEffectState @{pairNames} (r213PairCut 3)) demoRestored
demoRecoveryExactness = recoveryExactnessTheoremProof pairNames pairKeys 4 (r213PairCut 2) (r213PairCut 6)
  demoEpisode demoHandle Refl (traceIndependentUnderEmbedding demoBodyInAB r214PairIndependent) demoRestored
  (demoHandleRuns (projectEffectState @{pairNames} (r213PairCut 6)))

0 andTruePair : (a, b : Bool) -> (a && b) = True -> (a = True, b = True)
andTruePair True _ yes = (Refl, yes)
andTruePair False _ Refl impossible

0 noDeps : Binding Nat (FiberAt Nat ToyKey ToyValue ToyRuntime String) -> Bool
noDeps (Bind _ fiber) = null (dependencies (componentDependencies (fiberComponent fiber)))

0 noDeclaredDependency :
  (fibers : List (Binding Nat (FiberAt Nat ToyKey ToyValue ToyRuntime String))) ->
  allList noDeps fibers = True -> (actor : Nat) ->
  (fiber : Fiber Nat ToyKey ToyValue ToyRuntime String) ->
  lookupEntries @{pairNames} actor fibers = Just fiber ->
  (wanted : ToyKey) -> Elem wanted (dependencies (componentDependencies (fiberComponent fiber))) -> Void
noDeclaredDependency [] _ _ _ Refl _ _ impossible
noDeclaredDependency (Bind n current :: rest) noDepsHere actor fiber found wanted declared
  with (decEq @{pairNames} actor n)
  noDeclaredDependency (Bind actor current :: rest) noDepsHere actor fiber found wanted declared | Yes Refl =
    emptyRejectsMember _ (fst (andTruePair _ _ noDepsHere)) wanted
      (replace {p = \f => Elem wanted (dependencies (componentDependencies (fiberComponent f)))}
        (sym (justInjective found)) declared)
    where
      0 emptyRejectsMember : (ks : List ToyKey) -> null ks = True -> (k : ToyKey) -> Elem k ks -> Void
      emptyRejectsMember [] _ _ Here impossible
      emptyRejectsMember [] _ _ (There _) impossible
      emptyRejectsMember (_ :: _) Refl _ _ impossible

  noDeclaredDependency (Bind n current :: rest) noDepsHere actor fiber found wanted declared | No _ =
    noDeclaredDependency rest (snd (andTruePair _ _ noDepsHere)) actor fiber found wanted declared

0 acyclicWithoutDependencies : (state : PairState) -> allList noDeps (bindings (registry state)) = True ->
  PrecedenceAcyclic pairNames state
acyclicWithoutDependencies state clean actor (PrecedenceOne
  (MkPrecedenceEdge key _ consumer _ found _ declared)) =
    noDeclaredDependency (bindings (registry state)) clean actor consumer
      (lookupFiberEntries pairNames actor consumer (registry state) found) key declared
acyclicWithoutDependencies state clean _ (PrecedenceMore {middle}
  (MkPrecedenceEdge key _ consumer _ found _ declared) _) =
    noDeclaredDependency (bindings (registry state)) clean middle consumer
      (lookupFiberEntries pairNames middle consumer (registry state) found) key declared

public export
0 demoLifecycleSlice : Transitions (r213PairCut 5) (r213PairCut 6)
demoLifecycleSlice = MoreTransitions finishParent NoTransitions

export
0 demoLifecycleInAB : OccursIn finishParent pairAB
demoLifecycleInAB = demoBodyInAB finishParent (OccursLater (OccursLater OccursHere))

export
0 demoProgress : ProgressResult Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys 2 demoLifecycleSlice
demoProgress = progressTheoremProof pairNames pairKeys 2 (r213PairCut 5) (r213PairCut 6) demoLifecycleSlice
  (LifecycleOnlyStep finishParent NoTransitions Refl LifecycleOnlyEnd)
  (AlignedStep (LAdvance 4) LFinishTag Refl NoTransitions AlignedEnd) Refl
  (acyclicWithoutDependencies (r213PairCut 5) Refl) Refl Refl

||| At cut 6 the second registrar can still begin, so nonquietness is real.
export
0 demoNextLifecycleMove : LifecycleMove pairNames pairKeys (r213PairCut 6)
demoNextLifecycleMove = noDeadlock demoProgress Refl

export
0 demoFullTapeNotLifecycleOnly : LifecycleOnly pairAB -> Void
demoFullTapeNotLifecycleOnly (LifecycleOnlyStep _ _ yes _) = absurd yes

0 demoReached : ReachedFromEmpty Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys (r213PairCut 18)
demoReached = MkReachedFromEmpty (r213PairCut 0) pairAB (licensedAlignment r213PairPlan) Refl Refl

export
0 demoSupport : SupportMatchesActive pairNames pairKeys (r213PairCut 18)
demoSupport = supportAtQuiescenceTheoremProof Nat ToyKey ToyValue ToyRuntime String pairNames pairKeys
  r174ProvisionProtocol (r213PairCut 18) demoReached r213PairDiscipline
  (acyclicWithoutDependencies (r213PairCut 18) Refl) Refl Refl
  (replayTotal (nativeLeftReplay licensedPairNormalFormInputs))

export
0 demoCanonicalForm : PairCanonicalForm pairInputs licensedPairNormalFormInputs
demoCanonicalForm = licensedPairCanonicalForm

export
0 demoConfluence : PairPrunedComparison (r213PairCut 18) (fst r220BAPlan)
  (currentNameBijection (endpointRenaming pairInputs))
demoConfluence = licensedPairLeafPrunedConfluence

export
0 demoPaperWordDeterminism :
  (rho : NameBijection Nat **
    map (renamedGuardAction rho) (pairPaperWord pairBA pairAB pairInputsInAB pairCapitalInAB) =
      pairPaperWord pairAB pairBA pairInputs licensedPairNormalFormInputs)
demoPaperWordDeterminism = licensedPairPaperWordDeterminism

0 otherThanUnload : PairAction -> Bool
otherThanUnload (LUnload _) = False
otherThanUnload _ = True

0 unloadFree : {0 first, last : PairState} -> Transitions first last -> Bool
unloadFree NoTransitions = True
unloadFree (MoreTransitions edge rest) = otherThanUnload (transitionAction edge) && unloadFree rest

0 rejectUnloadAt : {0 first, last, before, after : PairState} ->
  (trace : Transitions first last) -> unloadFree trace = True ->
  (edge : Transition before after) -> OccursIn edge trace -> (actor : Nat) ->
  transitionAction edge = LUnload actor -> Void
rejectUnloadAt NoTransitions _ _ OccursHere _ _ impossible
rejectUnloadAt NoTransitions _ _ (OccursLater _) _ _ impossible
rejectUnloadAt (MoreTransitions edge rest) free edge OccursHere actor label =
  absurd (trans (sym (cong otherThanUnload label))
    (fst (andTruePair (otherThanUnload (transitionAction edge)) (unloadFree rest) free)))
rejectUnloadAt (MoreTransitions head rest) free edge (OccursLater later) actor label =
  rejectUnloadAt rest (snd (andTruePair (otherThanUnload (transitionAction head)) (unloadFree rest) free))
    edge later actor label

0 closingOccurs : {0 first, last : PairState} -> {0 trace : Transitions first last} -> {0 actor : Nat} ->
  (ep : LocatedClosedEpisode Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys actor trace) ->
  OccursIn (unloadTransition (closing (locatedEpisode ep))) trace
closingOccurs ep = replace {p = OccursIn (unloadTransition (closing (locatedEpisode ep)))}
  (locatedDecomposition ep) (occurrenceAppendRight (traceBeforeOpening ep) _ (OccursLater
    (replace {p = OccursIn (unloadTransition (closing (locatedEpisode ep)))}
      (sym (appendTransitionsAssociative (closedInside (locatedEpisode ep))
        (MoreTransitions (unloadTransition (closing (locatedEpisode ep))) NoTransitions) (traceAfterClosing ep)))
      (occurrenceAppendRight (closedInside (locatedEpisode ep))
        (MoreTransitions (unloadTransition (closing (locatedEpisode ep))) (traceAfterClosing ep)) OccursHere))))

||| Refutes the shared closed-episode premise, not the four theorems.
export
0 demoNoClosedEpisode : (actor : Nat) ->
  LocatedClosedEpisode Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys actor pairAB -> Void
demoNoClosedEpisode actor ep =
  rejectUnloadAt pairAB Refl (unloadTransition (closing (locatedEpisode ep))) (closingOccurs ep) actor Refl

||| Rank-admitted components of the fixture cannot be dependency consumers.
export
0 demoProtocolNoDependencies : (component : Component ToyKey ToyValue ToyRuntime String) ->
  (rank : Nat) -> r174ProvisionRank component = Just rank ->
  dependencies (componentDependencies component) = []
demoProtocolNoDependencies (MkComponent (MkCoeffectSpec [] _) _ _) _ _ = Refl
demoProtocolNoDependencies (MkComponent (MkCoeffectSpec (_ :: _) _) _ _) _ Refl impossible
