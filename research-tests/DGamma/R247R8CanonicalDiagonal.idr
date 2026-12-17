module DGamma.R247R8CanonicalDiagonal

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceCrossTraceSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O20AllNameSynchronizationSpike
import DGamma.CP5O20EndpointRebaseBoundarySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R247R8AlreadyAlignedConvergence
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| On the diagonal of an authentic canonical capital, build the matching,
||| no-move realization and all-name cut and consume them at the exact R8
||| canonical stage. A diagonal accepted input still supplies its generation
||| matching and must use the identity current-name bijection. This is not
||| bilateral convergence on distinct canonical histories.
public export
0 r247R8CanonicalDiagonal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> (original : Transitions initial final) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq original original) ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq original) ->
  (sameMap : expectedBridgeBijection inputs = identityNameBijection) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq original ->
  GeneratedOrchestrationMatched name key world error value nameEq original original (generatedGenerationBijection inputs) ->
  (matching : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq original original
    (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule capital) (canonicalSchedule capital) **
    operational : CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq original original inputs capital capital matching **
    CanonicalConvergenceResult name key world error value protocol nameEq keyEq original original inputs capital capital operational)
r247R8CanonicalDiagonal {name} {key} {world} {error} {value} protocol nameEq keyEq original inputs capital sameMap unique generated =
  consume (canonicalSupportOrdersMatchSpike nameEq keyEq protocol original original inputs capital capital unique unique generated)
  where
    0 idWord : (word : List name) -> word = map id word
    idWord [] = Refl
    idWord (head :: rest) = cong (head ::) (idWord rest)

    0 consume : (matching : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq original original
      (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule capital) (canonicalSchedule capital)) ->
      (matched : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq original original
        (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule capital) (canonicalSchedule capital) **
        operational : CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq original original inputs capital capital matched **
        CanonicalConvergenceResult name key world error value protocol nameEq keyEq original original inputs capital capital operational)
    consume matching = case r247R8AlreadyAlignedConvergence protocol nameEq keyEq original original inputs capital capital matching
      (replace {p = \renaming => supportOrder (canonicalSchedule capital) = map (renameBackward renaming) (supportOrder (canonicalSchedule capital))}
        (sym sameMap) (idWord (supportOrder (canonicalSchedule capital)))) unique unique generated
      (replace {p = \renaming => O20AllNameCut name key world error value nameEq renaming
        (canonicalFinal (canonicalSchedule capital)) (canonicalFinal (canonicalSchedule capital))}
        (sym sameMap) (o20IdentityAllNameCut nameEq (canonicalFinal (canonicalSchedule capital)))) of
      (operational ** convergence) => (matching ** operational ** convergence)
