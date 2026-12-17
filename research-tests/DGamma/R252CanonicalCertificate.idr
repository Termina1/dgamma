module DGamma.R252CanonicalCertificate

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import DGamma.R252OrderRoute
import DGamma.R252PlanAndInterpret
import DGamma.R252PlanOrderRoute
import DGamma.R252PlannedCertificate
import DGamma.R252RequestedCertificate
import DGamma.R252RouteOutput
import DGamma.R252SelectLegacyCanonicalRoute
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a canonical selector's checked Just return back through the
||| actual planner/interpreter call. Each requested intermediate support
||| word is the corresponding index of the realized native permutation.
public export
0 r252CanonicalCertificate :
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
  (picked : (route : R252OrderRoute name (supportOrder (canonicalSchedule leftCapital))
      (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital))) **
    (r252PlanOrderRoute nameEq (supportOrder (canonicalSchedule leftCapital))
      (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital))) = Just route,
     CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq left right inputs leftCapital rightCapital matching))) ->
  r252SelectLegacyCanonicalRoute protocol nameEq keyEq inputs leftCapital rightCapital matching unique = Just picked ->
  R252RequestedCertificate (fst picked) (selectedActorPermutation (snd (snd picked)))
r252CanonicalCertificate {name} {key} {world} {error} {value}
    protocol nameEq keyEq inputs leftCapital rightCapital matching unique picked returned =
  observe (r252PlanAndInterpret protocol nameEq keyEq (supportOrder (canonicalSchedule leftCapital))
    (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital)))
    (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital) (canonicalReplayPremises leftCapital)
    (capitalCanonicalUniqueInsertions name key world error value protocol nameEq keyEq leftCapital unique)) Refl
  where
    0 observe :
      (seen : Maybe (route : R252OrderRoute name (supportOrder (canonicalSchedule leftCapital))
        (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital))) **
        (r252PlanOrderRoute nameEq (supportOrder (canonicalSchedule leftCapital))
          (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital))) = Just route,
         R252RouteOutput name key world error value protocol nameEq keyEq (supportOrder (canonicalSchedule leftCapital))
          (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital)))
          (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital) (canonicalReplayPremises leftCapital)))) ->
      r252PlanAndInterpret protocol nameEq keyEq (supportOrder (canonicalSchedule leftCapital))
        (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital)))
        (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital) (canonicalReplayPremises leftCapital)
        (capitalCanonicalUniqueInsertions name key world error value protocol nameEq keyEq leftCapital unique) = seen ->
      R252RequestedCertificate (fst picked) (selectedActorPermutation (snd (snd picked)))
    observe Nothing exact = case trans (sym stopped) returned of Refl impossible
      where
        0 stopped : r252SelectLegacyCanonicalRoute protocol nameEq keyEq inputs leftCapital rightCapital matching unique = Nothing
        stopped = rewrite exact in Refl
    observe (Just (route ** (planned, output))) exact =
      replace {p = \actual => R252RequestedCertificate (fst actual) (selectedActorPermutation (snd (snd actual)))}
        (justInjective (trans (sym sealed) returned))
        (r252PlannedCertificate protocol nameEq keyEq (supportOrder (canonicalSchedule leftCapital))
          (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital)))
          (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital) (canonicalReplayPremises leftCapital)
          (capitalCanonicalUniqueInsertions name key world error value protocol nameEq keyEq leftCapital unique)
          (route ** (planned, output)) exact)
      where
        0 sealed : r252SelectLegacyCanonicalRoute protocol nameEq keyEq inputs leftCapital rightCapital matching unique =
          Just (route ** (planned, MkCertifiedOperationalCanonicalPermutation (routePermutation output) (routeFinal output)
            (routeTrace output) (routeBlocks output) (routePremises output) (routeRealized output)))
        sealed = rewrite exact in Refl
