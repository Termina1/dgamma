module DGamma.CP5Theorem73Bare

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5Theorem73BareInputs
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Candidate input derivation for bare wrappers of Theorem 73(1) and (2)
||| (lines 2302–2307, 2354–2361). This asks for even less than deriving the
||| birth bijection specifically from `chi`: the output may choose *any*
||| generation and endpoint bijections. The premises still compare generated
||| commands only in raw name coordinates, independently of births.
public export
0 FaithfulBareInputDerivation : (name, key, world, error : Type) -> (value : key -> Type) -> Type
FaithfulBareInputDerivation name key world error value =
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {0 initial, leftEnd, rightEnd : SystemState name key value world error} ->
  (left : Transitions initial leftEnd) -> (right : Transitions initial rightEnd) ->
  (0 empty : bindings (registry initial) = []) ->
  (0 wellFormed : registryWellFormed @{nameEq} @{keyEq} initial = True) ->
  (0 alignedL : AlignedTransitions name key world error value nameEq keyEq left) ->
  (0 alignedR : AlignedTransitions name key world error value nameEq keyEq right) ->
  (0 freshL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 freshR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 disciplineL : RegistrationDiscipline protocol nameEq left) ->
  (0 disciplineR : RegistrationDiscipline protocol nameEq right) ->
  (0 totalL : TraceComponentsTotal nameEq keyEq left) ->
  (0 totalR : TraceComponentsTotal nameEq keyEq right) ->
  (0 independentL : TraceIndependent name key world error value keyEq left) ->
  (0 independentR : TraceIndependent name key world error value keyEq right) ->
  (0 quietL : quiet @{nameEq} @{keyEq} leftEnd = True) ->
  (0 quietR : quiet @{nameEq} @{keyEq} rightEnd = True) ->
  (0 healthyL : noFailedFibers leftEnd = True) ->
  (0 healthyR : noFailedFibers rightEnd = True) ->
  (0 sameRoots : SameExternalOrchestration nameEq left right) ->
  (0 takenL : RegistrationsTaken protocol nameEq left) ->
  (0 takenR : RegistrationsTaken protocol nameEq right) ->
  (chi : NameBijection name) ->
  (0 sameGenerated : SameGeneratedOrchestrationUnder chi nameEq left right) ->
  (matched : SameOrchestrationModuloGenerated nameEq keyEq left right **
    GeneratedOrchestrationPaired name key world error value nameEq left right
      (generatedGenerationBijection matched))

||| Candidate for deriving the tree *before* comparing generated commands
||| (Theorem 73 proof, lines 2354–2361). This separates the tree claim from
||| both the cohort of generated commands and the endpoint name renaming.
public export
0 RegistrationTreesCorrespond : (name, key, world, error : Type) -> (value : key -> Type) -> Type
RegistrationTreesCorrespond name key world error value =
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {0 initial, leftEnd, rightEnd : SystemState name key value world error} ->
  (left : Transitions initial leftEnd) -> (right : Transitions initial rightEnd) ->
  (0 empty : bindings (registry initial) = []) ->
  (0 wellFormed : registryWellFormed @{nameEq} @{keyEq} initial = True) ->
  (0 alignedL : AlignedTransitions name key world error value nameEq keyEq left) ->
  (0 alignedR : AlignedTransitions name key world error value nameEq keyEq right) ->
  (0 freshL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 freshR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 disciplineL : RegistrationDiscipline protocol nameEq left) ->
  (0 disciplineR : RegistrationDiscipline protocol nameEq right) ->
  (0 totalL : TraceComponentsTotal nameEq keyEq left) ->
  (0 totalR : TraceComponentsTotal nameEq keyEq right) ->
  (0 independentL : TraceIndependent name key world error value keyEq left) ->
  (0 independentR : TraceIndependent name key world error value keyEq right) ->
  (0 quietL : quiet @{nameEq} @{keyEq} leftEnd = True) ->
  (0 quietR : quiet @{nameEq} @{keyEq} rightEnd = True) ->
  (0 healthyL : noFailedFibers leftEnd = True) ->
  (0 healthyR : noFailedFibers rightEnd = True) ->
  (0 sameRoots : SameExternalOrchestration nameEq left right) ->
  (0 takenL : RegistrationsTaken protocol nameEq left) ->
  (0 takenR : RegistrationsTaken protocol nameEq right) ->
  (rho : RegistrationGenerationBijection name **
    (ExternalRootBirthCorrespondence rho 0 left 0 right,
     RegistrationCorrespondenceByGeneration nameEq rho left right))

||| Proposed simultaneous derivation for the literal full-word reading of
||| Theorem 73(2) (lines 2306–2307, 2354–2361). Allowing the result to choose
||| any birth and endpoint bijections makes this weaker than asking it to
||| construct them specifically from `chi`.
public export
0 FullWordInputDerivation : (name, key, world, error : Type) -> (value : key -> Type) -> Type
FullWordInputDerivation name key world error value =
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {0 initial, leftEnd, rightEnd : SystemState name key value world error} ->
  (left : Transitions initial leftEnd) -> (right : Transitions initial rightEnd) ->
  (0 empty : bindings (registry initial) = []) ->
  (0 wellFormed : registryWellFormed @{nameEq} @{keyEq} initial = True) ->
  (0 alignedL : AlignedTransitions name key world error value nameEq keyEq left) ->
  (0 alignedR : AlignedTransitions name key world error value nameEq keyEq right) ->
  (0 freshL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 freshR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 disciplineL : RegistrationDiscipline protocol nameEq left) ->
  (0 disciplineR : RegistrationDiscipline protocol nameEq right) ->
  (0 totalL : TraceComponentsTotal nameEq keyEq left) ->
  (0 totalR : TraceComponentsTotal nameEq keyEq right) ->
  (0 independentL : TraceIndependent name key world error value keyEq left) ->
  (0 independentR : TraceIndependent name key world error value keyEq right) ->
  (0 quietL : quiet @{nameEq} @{keyEq} leftEnd = True) ->
  (0 quietR : quiet @{nameEq} @{keyEq} rightEnd = True) ->
  (0 healthyL : noFailedFibers leftEnd = True) ->
  (0 healthyR : noFailedFibers rightEnd = True) ->
  (0 takenL : RegistrationsTaken protocol nameEq left) ->
  (0 takenR : RegistrationsTaken protocol nameEq right) ->
  (chi : NameBijection name) ->
  (0 sameWord : SameOrchestrationWordUnder chi left right) ->
  (matched : SameOrchestrationModuloGenerated nameEq keyEq left right **
    GeneratedOrchestrationPaired name key world error value nameEq left right
      (generatedGenerationBijection matched))
