module DGamma.R253TwoRouteDecision

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R248SelectLegacyAdjacent
import DGamma.R246OperationalFinite
import DGamma.R252RouteFinite
import DGamma.R253TwoRouteRefusal
import DGamma.R253TwoRouteSelected
import DGamma.R253TwoRouteFiniteCount
import DGamma.R252InterpreterCertificate
import DGamma.R252RequestedCertificate
import Data.Either
import DGamma.R252InterpretLegacyRoute
import DGamma.R252OrderRoute
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift an exact second-query decision to the OLD interpreter. A caller
||| supplies its reason and readiness types plus the selector equations.
||| The produced equations and finite readback concern that actual run.
public export
0 r253TwoRouteDecision :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, middle, after : List name) -> {initial, final : SystemState name key value world error} ->
  (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (swap : AdjacentActorOrderSwap name before middle) ->
  (safe : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (first : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safe) ->
  r248SelectLegacyAdjacent protocol nameEq keyEq before middle source blocks premises unique = Just (swap ** safe ** first) ->
  {reason, ready : Type} ->
  Either (reason, r248SelectLegacyAdjacent protocol nameEq keyEq middle after
      (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)
      (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq first unique) = Nothing)
    (ready ->
     (selected : (secondSwap : AdjacentActorOrderSwap name middle after **
       secondSafe : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq secondSwap
         (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) **
       OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq secondSwap
         (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) secondSafe) **
       r248SelectLegacyAdjacent protocol nameEq keyEq middle after
         (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)
         (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq first unique) = Just selected)) ->
  Either (reason, r248SelectLegacyAdjacent protocol nameEq keyEq middle after
      (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)
      (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq first unique) = Nothing,
    r252InterpretLegacyRoute protocol nameEq keyEq (R252OrderNext middle (R252OrderNext after R252OrderDone)) source blocks premises unique =
      Left (R252RefusedLater R252RefusedHere))
    (ready ->
     (selected : (secondSwap : AdjacentActorOrderSwap name middle after **
       secondSafe : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq secondSwap
         (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) **
       OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq secondSwap
         (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) secondSafe) **
      (r248SelectLegacyAdjacent protocol nameEq keyEq middle after
         (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)
         (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq first unique) = Just selected,
       (out : R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises **
        (r252InterpretLegacyRoute protocol nameEq keyEq (R252OrderNext middle (R252OrderNext after R252OrderDone)) source blocks premises unique = Right out,
         R252RequestedCertificate (R252OrderNext middle (R252OrderNext after R252OrderDone)) (routePermutation out),
         finiteAdjacentSwapNodeCount (r252RouteFinite out) =
           finiteAdjacentSwapNodeCount (wholeBlockFiniteDerivation (blockSwapWholeDerivation first)) +
           finiteAdjacentSwapNodeCount (wholeBlockFiniteDerivation (blockSwapWholeDerivation (snd (snd selected)))))))))
r253TwoRouteDecision protocol nameEq keyEq before middle after source blocks premises unique swap safe first chosen (Left (why, refused)) =
  Left (why, refused, r253TwoRouteRefusal protocol nameEq keyEq before middle after source blocks premises unique swap safe first chosen refused)
r253TwoRouteDecision protocol nameEq keyEq before middle after source blocks premises unique swap safe first chosen (Right run) =
  Right (\input => case run input of
    ((next ** nextSafe ** second) ** exact) => ((next ** nextSafe ** second) **
      (exact, r253TwoRouteSelected protocol nameEq keyEq before middle after source blocks premises unique swap safe first chosen
        next nextSafe second exact)))
