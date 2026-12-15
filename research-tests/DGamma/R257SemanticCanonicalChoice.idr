module DGamma.R257SemanticCanonicalChoice

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R252OrderRoute
import DGamma.R252PlanOrderRoute
import DGamma.R252RequestedCertificate
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import DGamma.R256InterpretSemanticRoute
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Successful planned replay indexed by both genuine canonical schedules.
||| The right capital fixes the mapped order; it contributes no replay tape.
public export
record R257SemanticCanonicalChoice
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error) (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, leftFinal, rightFinal : SystemState name key value world error}
  {left : Transitions initial leftFinal} {right : Transitions initial rightFinal}
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right)
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left)
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right)
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq left) where
  constructor R257ChoseSemanticCanonical
  semanticCanonicalRoute : R252OrderRoute name (supportOrder (canonicalSchedule leftCapital))
    (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital)))
  semanticCanonicalOutput : R252RouteOutput name key world error value protocol nameEq keyEq
    (supportOrder (canonicalSchedule leftCapital))
    (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital)))
    (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital) (canonicalReplayPremises leftCapital)
  0 semanticPlannerExact : r252PlanOrderRoute nameEq (supportOrder (canonicalSchedule leftCapital))
    (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital))) = Just semanticCanonicalRoute
  0 semanticInterpreterExact : r256InterpretSemanticRoute protocol nameEq keyEq semanticCanonicalRoute
    (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital) (canonicalReplayPremises leftCapital)
    (capitalCanonicalUniqueInsertions name key world error value protocol nameEq keyEq leftCapital unique) = Right semanticCanonicalOutput
  0 semanticCanonicalRequests : R252RequestedCertificate semanticCanonicalRoute (routePermutation semanticCanonicalOutput)
