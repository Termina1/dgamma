module DGamma.R247SelectAlreadyAlignedOrders

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R247SupportWordDecision
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Executable restricted selection on two real canonical capitals: compare
||| the left support word with the right word in left names. Equal words
||| give Done on the EXACT left canonical tape and its own decomposition and
||| replay premises. Unequal words prove only that Done is not this choice.
public export
0 r247SelectAlreadyAlignedOrders :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (nameEq : DecEq name) -> {keyEq : DecEq key} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  (matching : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)) ->
  Either (Not (supportOrder (canonicalSchedule leftCapital) =
    map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital))))
  (operational : CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq left right inputs leftCapital rightCapital matching **
    the (end : SystemState name key value world error ** Transitions initial end)
      (operationalTargetFinal operational ** operationalTargetTrace operational) =
      (canonicalFinal (canonicalSchedule leftCapital) ** canonicalTrace (canonicalSchedule leftCapital)))
r247SelectAlreadyAlignedOrders {name} {key} {world} {error} {value} {protocol} nameEq {keyEq} {initial} {left} {right}
    inputs leftCapital rightCapital matching =
  case r247SupportWordDecision nameEq (supportOrder (canonicalSchedule leftCapital))
      (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital))) of
    No distinct => Left distinct
    Yes same => case seal _ same of
      (certificate ** blocks ** realized) =>
        Right (MkCertifiedOperationalCanonicalPermutation certificate _ _ blocks (canonicalReplayPremises leftCapital) realized ** Refl)
  where
    0 seal : (reachedOrder : List name) -> supportOrder (canonicalSchedule leftCapital) = reachedOrder ->
      (certificate : CertifiedActorPermutation name (supportOrder (canonicalSchedule leftCapital)) reachedOrder **
       blocks : ActorBlockDecomposition name key world error value nameEq keyEq reachedOrder (canonicalTrace (canonicalSchedule leftCapital)) **
       OperationalActorPermutation name key world error value protocol nameEq keyEq certificate
         (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital)
         (canonicalReplayPremises leftCapital) (canonicalTrace (canonicalSchedule leftCapital)))
    seal _ Refl = (ActorPermutationDone ** canonicalActorBlockDecomposition leftCapital **
      OperationalActorDone (canonicalActorBlockDecomposition leftCapital) (canonicalReplayPremises leftCapital))
