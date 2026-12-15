module DGamma.R257CertifiedSemanticCanonical

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R252RouteOutput
import DGamma.R257SemanticCanonicalChoice
import Decidable.Equality

%default total
%unbound_implicits off

||| Export the operational certificate from this exact successful output.
||| No equality between the reached tape and the independent right tape is used.
public export
0 r257CertifiedSemanticCanonical :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {unique : UniqueRawNameInsertions name key world error value nameEq keyEq left} ->
  (matching : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)) ->
  R257SemanticCanonicalChoice name key world error value protocol nameEq keyEq inputs leftCapital rightCapital unique ->
  CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq left right inputs leftCapital rightCapital matching
r257CertifiedSemanticCanonical matching (R257ChoseSemanticCanonical route output planned reached requests) =
  MkCertifiedOperationalCanonicalPermutation (routePermutation output) (routeFinal output)
    (routeTrace output) (routeBlocks output) (routePremises output) (routeRealized output)
