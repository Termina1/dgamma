module DGamma.R215StableSameInputs

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R215StableOwnerGap
import DGamma.CP5O19StableRootsSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R213TwoProvisionSanction
import DGamma.R214PairRuntime
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Reflexive root-birth generation matching still counts all native steps
||| for each birth ordinal; controls are not births.
export
0 stableRootBirthsIdentity : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (start : Nat) -> (trace : Transitions first last) ->
  ExternalRootBirthCorrespondence identityRegistrationGenerationBijection start trace start trace
stableRootBirthsIdentity start NoTransitions = ExternalRootBirthCorrespondenceEnd
stableRootBirthsIdentity start (MoreTransitions step rest) =
  consume (transitionAction step) Refl (stableRootBirthsIdentity (S start) rest)
  where
    0 skip : (action : Action name key value world error) -> transitionAction step = action ->
      isExternalRootBirthAction action = False ->
      ExternalRootBirthCorrespondence identityRegistrationGenerationBijection (S start) rest (S start) rest ->
      ExternalRootBirthCorrespondence identityRegistrationGenerationBijection start (MoreTransitions step rest) start (MoreTransitions step rest)
    skip action same internal tail = SkipLeftNonExternalRootBirth action step rest same internal
      (SkipRightNonExternalRootBirth action step rest same internal tail)
    0 consume : (action : Action name key value world error) -> transitionAction step = action ->
      ExternalRootBirthCorrespondence identityRegistrationGenerationBijection (S start) rest (S start) rest ->
      ExternalRootBirthCorrespondence identityRegistrationGenerationBijection start (MoreTransitions step rest) start (MoreTransitions step rest)
    consume (OInsert root Root component) same tail = MatchExternalRootBirth step rest step rest same same Refl tail
    consume (OInsert child (ChildOf parent) component) same tail = skip (OInsert child (ChildOf parent) component) same Refl tail
    consume (ORetire n) same tail = skip (ORetire n) same Refl tail
    consume (ORemove n) same tail = skip (ORemove n) same Refl tail
    consume (LBegin n) same tail = skip (LBegin n) same Refl tail
    consume (LAdvance n) same tail = skip (LAdvance n) same Refl tail
    consume (LDivert n) same tail = skip (LDivert n) same Refl tail
    consume (LLeave n) same tail = skip (LLeave n) same Refl tail
    consume (LUnload n) same tail = skip (LUnload n) same Refl tail

||| This diagonal witnesses the two real retained child births (5@3 and
||| 1@11), each in its actual surviving parent activation. It is not a
||| fabricated correspondence between swapped source traces.
export
0 r215PairGenerationTree : RegistrationCorrespondenceByGeneration
  (the (DecEq Nat) %search) identityRegistrationGenerationBijection
  (licensedTrace r213PairPlan) (licensedTrace r213PairPlan)
r215PairGenerationTree = MkRegistrationCorrespondenceByGeneration _ _
  (ordinary (OInsert 4 Root r174ProvisionParent) _ _ Refl Refl
    (ordinary (OInsert 0 Root r174ProvisionParent) _ _ Refl Refl
    (ordinary (LBegin 4) _ _ Refl Refl
    (keep 5 4 providerComponent _ _ Refl
    (MkRegistrationActivation (MkRegistrationGeneration 4 0) 2) Refl
    (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
     (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
     (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
     (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
     (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
     (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
     (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
     (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
     (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
     (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
     (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
     (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
     (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
     (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
     NoParentUnloadEnd))))))))))))))
    (ordinary (ORetire 5) _ _ Refl Refl
    (ordinary (LAdvance 4) _ _ Refl Refl
    (ordinary (ORemove 5) _ _ Refl Refl
    (ordinary (OInsert 6 Root providerComponent) _ _ Refl Refl
    (ordinary (ORetire 6) _ _ Refl Refl
    (ordinary (ORemove 6) _ _ Refl Refl
    (ordinary (LBegin 0) _ _ Refl Refl
    (keep 1 0 providerComponent _ _ Refl
    (MkRegistrationActivation (MkRegistrationGeneration 0 1) 10) Refl
    (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
     (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
     (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
     (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
     (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
     (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
     NoParentUnloadEnd))))))
    (ordinary (ORetire 1) _ _ Refl Refl
    (ordinary (LAdvance 0) _ _ Refl Refl
    (ordinary (ORemove 1) _ _ Refl Refl
    (ordinary (OInsert 2 Root providerComponent) _ _ Refl Refl
    (ordinary (ORetire 2) _ _ Refl Refl
    (ordinary (ORemove 2) _ _ Refl Refl
    RegistrationCorrespondenceEnd))))))))))))))))))
  where
    0 ordinary : {ordinal : Nat} -> {index, finalIndex : RegistrationIndexState Nat} ->
      {before, middle, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      (action : Action Nat ToyKey ToyValue ToyRuntime String) -> (step : Transition before middle) -> (rest : Transitions middle last) ->
      transitionAction step = action -> isGeneratedRegistrationAction action = False ->
      RegistrationTraceCorrespondence (the (DecEq Nat) %search) identityRegistrationGenerationBijection
        (S ordinal) (advanceRegistrationIndex @{(the (DecEq Nat) %search)} ordinal action index) rest finalIndex
        (S ordinal) (advanceRegistrationIndex @{(the (DecEq Nat) %search)} ordinal action index) rest finalIndex [] [] ->
      RegistrationTraceCorrespondence (the (DecEq Nat) %search) identityRegistrationGenerationBijection
        ordinal index (MoreTransitions step rest) finalIndex ordinal index (MoreTransitions step rest) finalIndex [] []
    ordinary action step rest exact internal tail = SkipLeftNonRegistration action step rest exact internal
      (SkipRightNonRegistration action step rest exact internal tail)
    0 keep : {ordinal : Nat} -> {index, finalIndex : RegistrationIndexState Nat} ->
      {before, middle, last : SystemState Nat ToyKey ToyValue ToyRuntime String} -> (child, parent : Nat) ->
      (component : Component ToyKey ToyValue ToyRuntime String) -> (step : Transition before middle) -> (rest : Transitions middle last) ->
      transitionAction step = OInsert child (ChildOf parent) component ->
      (activation : RegistrationActivation Nat) -> eventParentActivation (registrationEventAt @{(the (DecEq Nat) %search)} ordinal index child parent component) = Just activation ->
      NoParentUnload (eventParent (registrationEventAt @{(the (DecEq Nat) %search)} ordinal index child parent component)) rest ->
      RegistrationTraceCorrespondence (the (DecEq Nat) %search) identityRegistrationGenerationBijection
        (S ordinal) (advanceSurvivingRegistrationIndex @{(the (DecEq Nat) %search)} ordinal child parent component index) rest finalIndex
        (S ordinal) (advanceSurvivingRegistrationIndex @{(the (DecEq Nat) %search)} ordinal child parent component index) rest finalIndex [] [] ->
      RegistrationTraceCorrespondence (the (DecEq Nat) %search) identityRegistrationGenerationBijection
        ordinal index (MoreTransitions step rest) finalIndex ordinal index (MoreTransitions step rest) finalIndex [] []
    keep {ordinal} {index} child parent component step rest exact activation present noUnload tail =
      QueueLeftGeneratedRegistration step rest exact (MkSurvivingRegistration activation present noUnload)
        (MatchRightWithPendingLeft step rest exact (MkSurvivingRegistration activation present noUnload)
          [] (registrationEventAt @{(the (DecEq Nat) %search)} ordinal index child parent component) []
          (MkRegistrationEventMatch Refl activation activation present present Refl Refl Refl) tail)

||| Full original same-input relation, not just reflexive equality of root
||| lists: exact historical root ordinals, both native generated generations,
||| and the live endpoint name/generation identities all inhabit real fields.
export
0 r215SameInputsOnLicensedPair : SameOrchestrationModuloGenerated (the (DecEq Nat) %search)
  (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan) (licensedTrace r213PairPlan)
r215SameInputsOnLicensedPair = MkSameOrchestrationModuloGenerated identityRegistrationGenerationBijection
  (sameExternalOrchestrationReflexiveSpike (the (DecEq Nat) %search) (licensedTrace r213PairPlan))
  (stableRootBirthsIdentity 0 (licensedTrace r213PairPlan)) r215PairGenerationTree
  (MkCurrentEndpointRenaming identityNameBijection
    (\actor, fiber, found, root => Refl) (\actor, fiber, found, root => Refl)
    (\actor, generation, found => Right (generation ** (Refl, found)))
    (\actor, generation, found => Right (generation ** (Refl, found))))

||| Both views have the SAME native original, so genuine uniqueness,
||| independence, and A9 control correspondence coexist with the ownership
||| gap. This does not provide two complete canonical capitals: neither
||| their placement certificates nor a reversed target order is inferred.
export
0 r215LimitedOwnerGapUnderRealInputs :
  (GeneratedOrchestrationMatched Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
    (licensedTrace r213PairPlan) (licensedTrace r213PairPlan) (generatedGenerationBijection r215SameInputsOnLicensedPair),
   UniqueRawNameInsertions Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan),
   TraceIndependent Nat ToyKey ToyRuntime String ToyValue (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan),
   Not (fst (nativeBlockRootTape r213PairRightBlock) = fst (nativeBlockRootTape r215TrimmedRight)))
r215LimitedOwnerGapUnderRealInputs =
  (generatedOrchestrationReflexive Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (licensedTrace r213PairPlan),
    r213PairUnique, r214PairIndependent, r215ExactOwnerCoverageGap)
