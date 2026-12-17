module DGamma.R252PlannedCertificate

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import DGamma.R252InterpretLegacyRoute
import DGamma.R252InterpreterCertificate
import DGamma.R252OrderRoute
import DGamma.R252PlanAndInterpret
import DGamma.R252PlanOrderRoute
import DGamma.R252RequestedCertificate
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual plan-and-interpret return ties the producer's selected
||| route to every index of its executed certificate, not only endpoints.
public export
0 r252PlannedCertificate :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, after : List name) -> {initial, final : SystemState name key value world error} -> (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (picked : (route : R252OrderRoute name before after **
    (r252PlanOrderRoute nameEq before after = Just route,
     R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises))) ->
  r252PlanAndInterpret protocol nameEq keyEq before after source blocks premises unique = Just picked ->
  R252RequestedCertificate (fst picked) (routePermutation (snd (snd picked)))
r252PlannedCertificate {name} {key} {world} {error} {value}
    protocol nameEq keyEq before after source blocks premises unique (route ** (planned, output)) returned =
  r252InterpreterCertificate protocol nameEq keyEq route source blocks premises unique output
    (observe (r252InterpretLegacyRoute protocol nameEq keyEq route source blocks premises unique) Refl)
  where
    0 strip : {reason : R252OrderRoute name before after -> Type} ->
      Maybe (plan : R252OrderRoute name before after **
        (reason plan, R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises)) ->
      Maybe (R252OrderRoute name before after,
        R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises)
    strip Nothing = Nothing
    strip (Just (plan ** (_, actual))) = Just (plan, actual)

    0 observe : (seen : Either (R252RouteRefusal route) (R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises)) ->
      r252InterpretLegacyRoute protocol nameEq keyEq route source blocks premises unique = seen -> seen = Right output
    observe (Left failure) exact = case trans (sym stopped) (cong strip returned) of Refl impossible
      where
        0 stopped : strip (r252PlanAndInterpret protocol nameEq keyEq before after source blocks premises unique) = Nothing
        stopped = rewrite planned in rewrite exact in Refl
    observe (Right reached) exact = cong Right (cong snd (justInjective (trans (sym grasped) (cong strip returned))))
      where
        0 grasped : strip (r252PlanAndInterpret protocol nameEq keyEq before after source blocks premises unique) = Just (route, reached)
        grasped = rewrite planned in rewrite exact in Refl
