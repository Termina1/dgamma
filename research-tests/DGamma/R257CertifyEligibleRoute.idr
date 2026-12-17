module DGamma.R257CertifyEligibleRoute

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R252OrderRoute
import DGamma.R252RouteOutput
import DGamma.R256LegacyObstruction
import DGamma.R256ReadSemanticSelected
import DGamma.R256SelectSemanticAdjacent
import DGamma.R256SelectionFailure
import DGamma.R256SemanticCertificate
import DGamma.R257RouteEligibility
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Build an executable-route certificate from checking only local guards.
||| The roster proof rules out failure; the roster actually inspected by
||| the selector supplies the replay and its continuation's indices.
public export
0 r257CertifyEligibleRoute :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {before, after : List name} -> (route : R252OrderRoute name before after) ->
  {initial, final : SystemState name key value world error} -> (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  R257RouteEligibility protocol nameEq keyEq route source blocks premises unique ->
  (output : R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises **
    R256SemanticCertificate protocol nameEq keyEq route source blocks premises unique output)
r257CertifyEligibleRoute protocol nameEq keyEq R252OrderDone source blocks premises unique R257EligibleDone =
  (_ ** R256SemanticDone)
r257CertifyEligibleRoute {name} {key} {world} {error} {value} protocol nameEq keyEq {before}
    (R252OrderNext middle rest) source blocks premises unique (R257EligibleStep swap safety nominated passed family continue) =
  case r256ReadSemanticSelected protocol nameEq keyEq before middle source blocks premises unique swap safety nominated passed family of
    (step ** selected) =>
      case r257CertifyEligibleRoute protocol nameEq keyEq rest (blockSwapTrace step) (blockSwapBlocks step) (blockSwapPremises step)
          (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq step unique) (continue step selected) of
        (suffix ** checked) => (_ ** R256SemanticStep swap safety step selected checked)
