module DGamma.R252RouteOutput

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import Decidable.Equality

%default total
%unbound_implicits off

||| Successful execution seals the reached trace and its capital together
||| with the exact source-to-return operational chain. The target order is
||| indexed; the target trace is an output, never a request parameter.
public export
record R252RouteOutput
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error) (nameEq : DecEq name) (keyEq : DecEq key)
  (before, after : List name)
  {initial, sourceFinal : SystemState name key value world error}
  (source : Transitions initial sourceFinal)
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source)
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) where
  constructor R252ReachedRoute
  routePermutation : CertifiedActorPermutation name before after
  routeFinal : SystemState name key value world error
  routeTrace : Transitions initial routeFinal
  routeBlocks : ActorBlockDecomposition name key world error value nameEq keyEq after routeTrace
  routePremises : ReplayInvariantBundle name key world error value protocol nameEq keyEq routeTrace
  routeUnique : UniqueRawNameInsertions name key world error value nameEq keyEq routeTrace
  routeRealized : OperationalActorPermutation name key world error value protocol nameEq keyEq
    routePermutation source blocks premises routeTrace
