module DGamma.R253TwoRouteFiniteCount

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
import DGamma.R253TwoRouteSuccess
import DGamma.R252InterpretLegacyRoute
import DGamma.R252OrderRoute
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The authenticated interpreter output has exactly the two native
||| crossing counts added together. The count is read on its own finite
||| derivation, not on a newly supplied or expected target tape.
public export
0 r253TwoRouteFiniteCount :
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
  (secondSwap : AdjacentActorOrderSwap name middle after) ->
  (secondSafe : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq secondSwap
    (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)) ->
  (second : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq secondSwap
    (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) secondSafe) ->
  r248SelectLegacyAdjacent protocol nameEq keyEq middle after (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)
    (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq first unique) = Just (secondSwap ** secondSafe ** second) ->
  (output : R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises) ->
  r252InterpretLegacyRoute protocol nameEq keyEq (R252OrderNext middle (R252OrderNext after R252OrderDone)) source blocks premises unique = Right output ->
  finiteAdjacentSwapNodeCount (r252RouteFinite output) =
    finiteAdjacentSwapNodeCount (wholeBlockFiniteDerivation (blockSwapWholeDerivation first)) +
    finiteAdjacentSwapNodeCount (wholeBlockFiniteDerivation (blockSwapWholeDerivation second))
r253TwoRouteFiniteCount {name} {key} {world} {error} {value} protocol nameEq keyEq before middle after
    source blocks premises unique swap safe first chosen secondSwap secondSafe second selected output returned =
  readOutput output (trans (sym (r253TwoRouteSuccess protocol nameEq keyEq before middle after source blocks premises unique
    swap safe first chosen secondSwap secondSafe second selected)) returned)
  where
    0 readOutput : (candidate : R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises) ->
      Right (R252ReachedRoute (ActorPermutationStep swap (ActorPermutationStep secondSwap ActorPermutationDone))
        (blockSwapFinal second) (blockSwapTrace second) (blockSwapBlocks second) (blockSwapPremises second)
        (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq second
          (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq first unique))
        (OperationalActorStep swap (ActorPermutationStep secondSwap ActorPermutationDone) blocks premises safe first
          (OperationalActorStep secondSwap ActorPermutationDone (blockSwapBlocks first) (blockSwapPremises first) secondSafe second
            (OperationalActorDone (blockSwapBlocks second) (blockSwapPremises second))))) =
        the (Either (R252RouteRefusal (R252OrderNext middle (R252OrderNext after R252OrderDone))) _) (Right candidate) ->
      finiteAdjacentSwapNodeCount (r252RouteFinite candidate) =
        finiteAdjacentSwapNodeCount (wholeBlockFiniteDerivation (blockSwapWholeDerivation first)) +
        finiteAdjacentSwapNodeCount (wholeBlockFiniteDerivation (blockSwapWholeDerivation second))
    readOutput _ Refl = trans (o19AppendFiniteCount (wholeBlockFiniteDerivation (blockSwapWholeDerivation first))
        (o19AppendFinite (wholeBlockFiniteDerivation (blockSwapWholeDerivation second)) FiniteAdjacentSwapDone))
      (cong (finiteAdjacentSwapNodeCount (wholeBlockFiniteDerivation (blockSwapWholeDerivation first)) +)
        (trans (o19AppendFiniteCount (wholeBlockFiniteDerivation (blockSwapWholeDerivation second)) FiniteAdjacentSwapDone)
          (plusZeroRightNeutral (finiteAdjacentSwapNodeCount (wholeBlockFiniteDerivation (blockSwapWholeDerivation second))))))
