module DGamma.R249CanonicalSelectionTransfersSuccess

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R224LegacySyntax
import DGamma.R247SupportWordDecision
import DGamma.R248FindAdjacentOrderSwap
import DGamma.R248SwapOrderWitness
import DGamma.R248CheckNoGeneratedChild
import DGamma.R248CheckSwapSafety
import DGamma.R248CheckLegacyBlocks
import DGamma.R248SelectLegacyAdjacent
import DGamma.R248SelectLegacyCanonicalAdjacent
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Success of the canonical selector's own exact legacy call implies
||| success of the outer selector. Observe the call, rather than assuming a
||| nonemptiness law about arbitrary capitals or requested order words.
public export
0 r249CanonicalSelectionTransfersSuccess :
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
  isJust (r248SelectLegacyAdjacent protocol nameEq keyEq (supportOrder (canonicalSchedule leftCapital))
    (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital)))
    (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital)
    (canonicalReplayPremises leftCapital) (capitalCanonicalUniqueInsertions name key world error value protocol nameEq keyEq leftCapital unique)) = True ->
  isJust (r248SelectLegacyCanonicalAdjacent protocol nameEq keyEq inputs leftCapital rightCapital matching unique) = True
r249CanonicalSelectionTransfersSuccess {name} {key} {world} {error} {value} protocol nameEq keyEq inputs leftCapital rightCapital matching unique positive =
  inspect (r248SelectLegacyAdjacent protocol nameEq keyEq (supportOrder (canonicalSchedule leftCapital))
    (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital)))
    (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital)
    (canonicalReplayPremises leftCapital) (capitalCanonicalUniqueInsertions name key world error value protocol nameEq keyEq leftCapital unique)) Refl positive
  where
    0 inspect :
      (seen : Maybe (swap : AdjacentActorOrderSwap name (supportOrder (canonicalSchedule leftCapital))
        (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital))) **
        safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap
          (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital) (canonicalReplayPremises leftCapital) **
        OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap
          (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital) (canonicalReplayPremises leftCapital) safety)) ->
      r248SelectLegacyAdjacent protocol nameEq keyEq (supportOrder (canonicalSchedule leftCapital))
        (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital)))
        (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital)
        (canonicalReplayPremises leftCapital) (capitalCanonicalUniqueInsertions name key world error value protocol nameEq keyEq leftCapital unique) = seen ->
      isJust seen = True ->
      isJust (r248SelectLegacyCanonicalAdjacent protocol nameEq keyEq inputs leftCapital rightCapital matching unique) = True
    inspect Nothing observed positive = case positive of Refl impossible
    inspect (Just (swap ** safety ** step)) observed positive = rewrite observed in Refl
