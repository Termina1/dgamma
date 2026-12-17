module DGamma.R248SelectLegacyCanonicalAdjacent

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.R248SelectLegacyAdjacent
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Try a single genuine legacy transposition between two accepted canonical
||| support words. Both capitals are authoritative; compute the desired
||| order from the right one and the accepted name map. Derive uniqueness
||| through actual reduction/sorting and inspect the actual left blocks.
||| No target trace, decomposition, safety or endpoint is an argument.
public export
0 r248SelectLegacyCanonicalAdjacent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  (matching : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq left ->
  Maybe (CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq left right inputs leftCapital rightCapital matching)
r248SelectLegacyCanonicalAdjacent {name} {key} {world} {error} {value} protocol nameEq keyEq inputs leftCapital rightCapital matching unique =
  case r248SelectLegacyAdjacent protocol nameEq keyEq (supportOrder (canonicalSchedule leftCapital))
      (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital)))
      (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital)
      (canonicalReplayPremises leftCapital) (capitalCanonicalUniqueInsertions name key world error value protocol nameEq keyEq leftCapital unique) of
    Nothing => Nothing
    Just (swap ** safety ** step) =>
      Just (MkCertifiedOperationalCanonicalPermutation (ActorPermutationStep swap ActorPermutationDone)
        (blockSwapFinal step) (blockSwapTrace step) (blockSwapBlocks step) (blockSwapPremises step)
        (OperationalActorStep swap ActorPermutationDone (canonicalActorBlockDecomposition leftCapital) (canonicalReplayPremises leftCapital)
          safety step (OperationalActorDone (blockSwapBlocks step) (blockSwapPremises step))))
