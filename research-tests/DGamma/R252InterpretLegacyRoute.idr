module DGamma.R252InterpretLegacyRoute

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.R248SelectLegacyAdjacent
import DGamma.R252OrderRoute
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import Decidable.Equality

%default total
%unbound_implicits off

||| Interpret only the requests supplied, stopping at the first refusal.
||| Every recursive call uses the actual previous replay and the unique
||| insertion proof transported along that replay, not an expected tape.
public export
0 r252InterpretLegacyRoute :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {before, after : List name} -> (route : R252OrderRoute name before after) ->
  {initial, sourceFinal : SystemState name key value world error} ->
  (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  Either (R252RouteRefusal route) (R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises)
r252InterpretLegacyRoute {sourceFinal} protocol nameEq keyEq R252OrderDone source blocks premises unique =
  Right (R252ReachedRoute ActorPermutationDone sourceFinal source blocks premises unique (OperationalActorDone blocks premises))
r252InterpretLegacyRoute {name} {key} {world} {error} {value} protocol nameEq keyEq {before}
    (R252OrderNext middle rest) source blocks premises unique =
  case r248SelectLegacyAdjacent protocol nameEq keyEq before middle source blocks premises unique of
    Nothing => Left R252RefusedHere
    Just (swap ** safety ** step) =>
      case r252InterpretLegacyRoute protocol nameEq keyEq rest (blockSwapTrace step)
          (blockSwapBlocks step) (blockSwapPremises step)
          (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq step unique) of
        Left refusal => Left (R252RefusedLater refusal)
        Right (R252ReachedRoute certificate final reached reachedBlocks reachedPremises reachedUnique realized) =>
          Right (R252ReachedRoute (ActorPermutationStep swap certificate) final reached reachedBlocks reachedPremises reachedUnique
            (OperationalActorStep swap certificate blocks premises safety step realized))
