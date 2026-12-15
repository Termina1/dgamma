module DGamma.R257SelectSemanticCanonicalRoute

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R257CertifiedSemanticCanonical
import DGamma.R257SelectSemanticCanonicalChoice
import DGamma.R257SemanticCanonicalChoice
import Decidable.Equality

%default total
%unbound_implicits off

||| Semantic-legacy twin of the R252 canonical selector. Both observations,
||| every requested intermediate word, and the linked operational payload
||| are returned on success. Nothing is only refusal of this planned route.
public export
0 r257SelectSemanticCanonicalRoute :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  (matching : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  Maybe (choice : R257SemanticCanonicalChoice name key world error value protocol nameEq keyEq inputs leftCapital rightCapital unique **
    certified : CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq left right inputs leftCapital rightCapital matching **
    r257CertifiedSemanticCanonical matching choice = certified)
r257SelectSemanticCanonicalRoute protocol nameEq keyEq inputs leftCapital rightCapital matching unique =
  case r257SelectSemanticCanonicalChoice protocol nameEq keyEq inputs leftCapital rightCapital unique of
    Nothing => Nothing
    Just choice => Just (choice ** r257CertifiedSemanticCanonical matching choice ** Refl)
