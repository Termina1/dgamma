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
