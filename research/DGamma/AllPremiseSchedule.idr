module DGamma.AllPremiseSchedule

-- All ten applications use leftTape, except Theorem 73 compares leftTape
-- with rightTape. Each has 19 checked edges from cut0 to cut19. Actors
-- 0/1/2/3 are P (provider), C (consumer), R (registrar), and R's child J.
-- P installs k before C commits it. After C finishes, P retires and leaves,
-- disabling C's target. C must leave and unload before P can unload.
-- R registers J at tag 0, and J
-- retires without beginning. The two words exchange C's and R's L-Leave
-- at edges 14 and 15; their orchestration words agree literally.
--
-- Thm 59      -> schedulePreservation
-- Thm 61      -> scheduleRecoveryExactness     (R prefix, cuts 7–10)
-- Cor 62      -> scheduleTerminalRecovery     (C episode, cuts 5–18)
-- Thm 63      -> scheduleOrdering              (P contains C; actual k resolution)
-- Thm 64      -> scheduleResolutionCoherence   (C episode, cuts 5–18)
-- Thm 66      -> scheduleProgress              (P Begin, cuts 3–4)
-- Lem 68/70   -> scheduleSupport               (quiet cut 19)
-- Lem 72      -> scheduleDeletion              (R episode withdraws J)
-- Thm 73(1)   -> scheduleCanonicalForm          (theorem73CanonicalFormOrderFree)
-- Thm 73(2)   -> scheduleConfluence             (theorem73ConfluenceOrderFree)
-- leftPrunesChild and rightPrunesChild certify J in the actual withdrawal
-- lists without evaluating either reduction at the concrete schedule.

import DGamma.AllPremiseCapital
import DGamma.AllPremiseConfluence
import DGamma.AllPremiseEffects
import DGamma.AllPremiseEpisodes
import DGamma.AllPremiseInputs
import DGamma.AllPremiseProtocol
import DGamma.AllPremiseTape
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP4DeletionTheorem
import DGamma.CP4Lemma70
import DGamma.CP4ProgressProof
import DGamma.CP4RecoveryReplay
import DGamma.CP4ResolutionCoherence
import DGamma.CP4Support
import DGamma.CP4SupportSolution
import DGamma.CP4TerminalRecovery
import DGamma.CP5CanonicalOccurrenceCapital
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.Metatheory
import DGamma.Ordering
import Data.List.Elem
import Data.Maybe
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

public export
data PreservedSchedule : {first, last : W} -> Transitions first last -> Type where
  EndPreserved : {0 state : W} -> registryWellFormed @{names} @{keys} state = True ->
    PreservedSchedule (the (Transitions state state) NoTransitions)
  StepPreserved : {0 first, next, last : W} -> {0 edge : Transition first next} -> {0 tail : Transitions next last} ->
    registryWellFormed @{names} @{keys} first = True ->
    PreservedSchedule tail -> PreservedSchedule (MoreTransitions edge tail)

0 preserveAll : {first, last : W} -> {0 tape : Transitions first last} ->
  AlignedTransitions Nat () () Void (const ()) names keys tape ->
  registryWellFormed @{names} @{keys} first = True -> PreservedSchedule tape
preserveAll AlignedEnd ok = EndPreserved ok
preserveAll {first} (AlignedStep {middle} action tag checked tail alignedTail) ok =
  StepPreserved ok (preserveAll alignedTail
    (preservationTheoremProof names keys action first middle tag ok
      (checkedActionProjects names keys action first middle tag checked)))

export
0 schedulePreservation : PreservedSchedule leftTape
schedulePreservation = preserveAll (aligned leftCapital) Refl

0 recoveryHandle : AccumulatorHandle () (const ()) ()
recoveryHandle = MkAccumulatorHandle emptySpec emptyOwned rUndo

public export
0 restoredRegistrar : E
restoredRegistrar = setEffectTable @{names} 2 (ownedValues (fiberTable rEnd)) (projectEffectState @{names} cut10)

export
0 scheduleRecoveryExactness : ForeignReplay Nat () () Void (const ()) keys 2
  (prefixTransitions recoveryPrefix) (projectEffectState @{names} cut8) restoredRegistrar
scheduleRecoveryExactness = recoveryExactnessTheoremProof names keys 2 cut7 cut10 recoveryPrefix
  recoveryHandle Refl (traceIndependentUnderEmbedding recoveryInTape leftIndependent) restoredRegistrar Refl

0 consumerIndependent : TraceIndependent Nat () () Void (const ()) keys (closedTransitions closedConsumer)
consumerIndependent = traceIndependentUnderEmbedding consumerInTape leftIndependent

export
0 scheduleTerminalRecovery : ForeignReplay Nat () () Void (const ()) keys 1
  (closedTransitions closedConsumer) (projectEffectState @{names} cut6) (projectEffectState @{names} cut18)
scheduleTerminalRecovery = terminalRecoveryTheoremProof names keys 1 cut5 cut18 closedConsumer consumerIndependent

export
0 scheduleOrdering : (episode : LE 0 ** OrderingResult Nat () () Void (const ()) names keys 0 1
  leftTape episode locatedConsumer ())
scheduleOrdering = orderingTheoremProof names keys cut0 cut19 leftTape (aligned leftCapital) Refl Refl
  1 0 absurd () Refl locatedConsumer Refl

export
0 scheduleResolutionCoherence : (providers : List Nat **
  (committedProvidersAt @{names} 1 cut6 = Just providers,
   ResolutionStructure Nat () () Void (const ()) names keys 1 providers (closedInside closedConsumer),
   ForeignReplay Nat () () Void (const ()) keys 1 (closedTransitions closedConsumer)
     (projectEffectState @{names} cut6) (projectEffectState @{names} cut18)))
scheduleResolutionCoherence = resolutionCoherenceTheoremProof names keys 1 cut5 cut18 closedConsumer consumerIndependent

0 precedenceSupportPath : {first, last : Nat} -> {state : W} ->
  PrecedencePath names state first last -> SupportPath names state first last
precedenceSupportPath (PrecedenceOne edge) = SupportPathOne (SupportPrecedence edge)
precedenceSupportPath (PrecedenceMore edge rest) = SupportPathMore (SupportPrecedence edge) (precedenceSupportPath rest)

0 rankedAcyclic : {state : W} ->
  (reached : ReachedFromEmpty Nat () () Void (const ()) names keys state) ->
  RegistrationDiscipline protocol names (reachTrace reached) -> PrecedenceAcyclic names state
rankedAcyclic {state} reached discipline n path =
  let 0 provenance = registrationDisciplineProvenance protocol names (reachTrace reached) discipline in
  supportCombinedWellFounded protocol names state
    (reachedRegistryProtocolRanked protocol names keys reached provenance)
    (reachedRegistryParentRanksIncrease protocol names keys reached provenance) n (precedenceSupportPath path)

0 rootsTape : Transitions cut0 cut3
rootsTape = MoreTransitions edge0 (MoreTransitions edge1 (MoreTransitions edge2 NoTransitions))

0 rootsReached : ReachedFromEmpty Nat () () Void (const ()) names keys cut3
rootsReached = MkReachedFromEmpty cut0 rootsTape
  (AlignedStep (OInsert 0 Root provider) OInsertTag edge0Checked _ $
   AlignedStep (OInsert 1 Root consumer) OInsertTag edge1Checked _ $
   AlignedStep (OInsert 2 Root registrar) OInsertTag edge2Checked _ AlignedEnd) Refl Refl

0 rootsDiscipline : RegistrationDiscipline protocol names rootsTape
rootsDiscipline = RegistrationDisciplineStep edge0 _ (0 ** Refl) $
  RegistrationDisciplineStep edge1 _ (1 ** Refl) $
  RegistrationDisciplineStep edge2 _ (0 ** Refl) RegistrationDisciplineEnd

public export
0 lifecycleSlice : Transitions cut3 cut4
lifecycleSlice = MoreTransitions edge3 NoTransitions

export
0 lifecycleInSchedule : OccursIn edge3 leftTape
lifecycleInSchedule = OccursLater (OccursLater (OccursLater OccursHere))

export
0 scheduleProgress : ProgressResult Nat () () Void (const ()) names keys 1 lifecycleSlice
scheduleProgress = progressTheoremProof names keys 1 cut3 cut4 lifecycleSlice
  (LifecycleOnlyStep edge3 NoTransitions Refl LifecycleOnlyEnd)
  (AlignedStep (LBegin 0) LBeginTag edge3Checked NoTransitions AlignedEnd) Refl
  (rankedAcyclic rootsReached rootsDiscipline) Refl Refl

export
0 nextMove : LifecycleMove names keys cut4
nextMove = noDeadlock scheduleProgress Refl

0 finalReached : ReachedFromEmpty Nat () () Void (const ()) names keys cut19
finalReached = MkReachedFromEmpty cut0 leftTape (aligned leftCapital) Refl Refl

0 endQuiet : quiet @{names} @{keys} cut19 = True
endQuiet = Refl

0 endHealthy : noFailedFibers cut19 = True
endHealthy = Refl

export
0 scheduleSupport : SupportMatchesActive names keys cut19
scheduleSupport = supportAtQuiescenceTheoremProof Nat () (const ()) () Void names keys protocol cut19
  finalReached (disciplined leftCapital) (rankedAcyclic finalReached (disciplined leftCapital))
  endQuiet endHealthy (provisionTotal leftCapital)

0 notRegistrar : (birth : RegistrationGeneration Nat) -> Elem birth [registrarChild] ->
  Not (generationName birth = 2)
notRegistrar _ Here = absurd
notRegistrar _ (There later) = absurd later

export
0 scheduleDeletion : DeletionResult Nat () () Void (const ()) names keys leftTape 2 locatedRegistrar
  [registrarChild] 7 liveBeforeRegistrar
scheduleDeletion = deletionTheoremProof names keys protocol cut0 cut19 leftTape
  (aligned leftCapital) (disciplined leftCapital) Refl Refl endQuiet endHealthy
  (provisionTotal leftCapital) leftIndependent 2 locatedRegistrar [registrarChild]
  notRegistrar 7 liveBeforeRegistrar registrarScan registeredDuring noRegistrarDependentClose childNeverBegins

export
0 scheduleCanonicalForm : CanonicalApplication leftTape rightTape scheduleInputs
  (reduction leftTape leftCapital endQuiet endHealthy leftIndependent)
  (reduction rightTape rightCapital endQuiet endHealthy rightIndependent)
scheduleCanonicalForm = applyCanonical leftTape rightTape leftCapital rightCapital endQuiet endQuiet endHealthy endHealthy
  leftIndependent rightIndependent scheduleInputs leftUnique rightUnique scheduleA9

export
0 scheduleConfluence : ConfluenceApplication {endL = cut19} {endR = cut19}
  (currentNameBijection (endpointRenaming scheduleInputs))
  (endpointWithdrawnNames (cumulativeEndpoint (reduction leftTape leftCapital endQuiet endHealthy leftIndependent)))
  (endpointWithdrawnNames (cumulativeEndpoint (reduction rightTape rightCapital endQuiet endHealthy rightIndependent)))
scheduleConfluence = applyConfluence leftTape rightTape leftCapital rightCapital endQuiet endQuiet endHealthy endHealthy
  leftIndependent rightIndependent scheduleInputs leftUnique rightUnique scheduleA9

||| Both exact withdrawal lists in scheduleConfluence really contain J.
export
0 leftPrunesChild : PrunesActor 3
  (endpointWithdrawnNames (cumulativeEndpoint (reduction leftTape leftCapital endQuiet endHealthy leftIndependent)))
leftPrunesChild = classifyPruning leftTape leftCapital endQuiet endHealthy leftIndependent
  leftUnique registrarChild leftChildClassified jRet Refl

export
0 rightPrunesChild : PrunesActor 3
  (endpointWithdrawnNames (cumulativeEndpoint (reduction rightTape rightCapital endQuiet endHealthy rightIndependent)))
rightPrunesChild = classifyPruning rightTape rightCapital endQuiet endHealthy rightIndependent
  rightUnique registrarChild rightChildClassified jRet Refl
