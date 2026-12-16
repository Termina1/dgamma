module DGamma.CP5O19TryOperationalPermutationSpike

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceCrossTraceSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19LegacyRosterSpike
import DGamma.CP5O20OrientedPermutationSpike
import DGamma.CP5O20SafeBlockSelectionSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5UniqueRawNameCanonicalCapital
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
record RealizedActorPath
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key) (sourceOrder, targetOrder : List name)
  {initial, sourceFinal : SystemState name key value world error}
  (source : Transitions initial sourceFinal)
  (sourceBlocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source)
  (sourcePremises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) where
  constructor MkRealizedActorPath
  realPathCertificate : CertifiedActorPermutation name sourceOrder targetOrder
  realPathFinal : SystemState name key value world error
  realPathTrace : Transitions initial realPathFinal
  realPathBlocks : ActorBlockDecomposition name key world error value nameEq keyEq targetOrder realPathTrace
  realPathPremises : ReplayInvariantBundle name key world error value protocol nameEq keyEq realPathTrace
  realPathDerivation : OperationalActorPermutation name key world error value protocol nameEq keyEq
    realPathCertificate source sourceBlocks sourcePremises realPathTrace

||| Try the selected path on the actual reached trace at each exchange.
||| Every positive result carries genuine local diamonds and reached trace
||| capital. Rejection means this literal path did not pass the restricted
||| checker; it does not refute a nominal path or prescribe another order.
export
0 tryRealizeActorPath :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {licence : name -> name -> Type} ->
  {sourceOrder, targetOrder : List name} ->
  {initial, sourceFinal : SystemState name key value world error} ->
  (source : Transitions initial sourceFinal) ->
  (sourceBlocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (sourcePremises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  LicensedActorPermutation name licence sourceOrder targetOrder ->
  Maybe (RealizedActorPath name key world error value protocol nameEq keyEq sourceOrder targetOrder source sourceBlocks sourcePremises)
tryRealizeActorPath {sourceFinal} nameEq keyEq protocol source blocks premises unique LicensedActorDone =
  Just (MkRealizedActorPath ActorPermutationDone sourceFinal source blocks premises (OperationalActorDone blocks premises))
tryRealizeActorPath {name} {key} {world} {error} {value} nameEq keyEq protocol {sourceOrder}
  source blocks premises unique (LicensedActorStep swap allowed rest) =
    case o20ChosenActorFacts swap of
      (leftIn, rightIn, before) =>
        case o20CheckSafetyAtMembers nameEq keyEq protocol swap source blocks premises leftIn rightIn before of
          Nothing => Nothing
          Just safety => case checkLegacyRoster nameEq sourceOrder (decomposedBlock blocks) of
            Nothing => Nothing
            Just actorOnly => realizeStep safety
              (operationalAdjacentBlockSwapSpike nameEq keyEq protocol swap source blocks premises unique safety actorOnly)
  where
    0 realizeStep : (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
      OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety ->
      Maybe (RealizedActorPath name key world error value protocol nameEq keyEq sourceOrder targetOrder source blocks premises)
    realizeStep safety step =
      case tryRealizeActorPath nameEq keyEq protocol (blockSwapTrace step) (blockSwapBlocks step) (blockSwapPremises step)
        (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq step unique) rest of
        Nothing => Nothing
        Just reached => Just (MkRealizedActorPath (ActorPermutationStep swap (realPathCertificate reached))
          (realPathFinal reached) (realPathTrace reached) (realPathBlocks reached) (realPathPremises reached)
          (OperationalActorStep swap (realPathCertificate reached) blocks premises safety step (realPathDerivation reached)))

||| Native, sound positive selection from the same canonical capital. The
||| selected order is producer-owned; the accepted support and occurrence
||| proofs are not swapped out for a user-provided schedule. There is no
||| general success claim while forced-root exchanges remain unsupported.
export
0 trySelectOperationalCanonicalPermutation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  (0 leftUnique : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 rightUnique : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (matching : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)) ->
  Maybe (CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq
    left right inputs leftCapital rightCapital matching)
trySelectOperationalCanonicalPermutation {name} {key} {world} {error} {value}
  nameEq keyEq protocol left right inputs leftCapital rightCapital leftUnique rightUnique matching =
    map (\path => MkCertifiedOperationalCanonicalPermutation (realPathCertificate path) (realPathFinal path)
      (realPathTrace path) (realPathBlocks path) (realPathPremises path) (realPathDerivation path))
      (tryRealizeActorPath nameEq keyEq protocol (canonicalTrace (canonicalSchedule leftCapital))
        (canonicalActorBlockDecomposition leftCapital) (canonicalReplayPremises leftCapital)
        (capitalCanonicalUniqueInsertions name key world error value protocol nameEq keyEq leftCapital leftUnique)
        (selectSupportedCanonicalPermutation nameEq keyEq protocol left right inputs leftCapital rightCapital
          leftUnique rightUnique matching))
