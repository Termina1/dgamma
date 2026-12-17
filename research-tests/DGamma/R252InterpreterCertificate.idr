module DGamma.R252InterpreterCertificate

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R248SelectLegacyAdjacent
import DGamma.R252InterpretLegacyRoute
import DGamma.R252OrderRoute
import DGamma.R252RequestedCertificate
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import Decidable.Equality

%default total
%unbound_implicits off

||| Successful interpretation used every requested word in order. This
||| reads back the intermediate indices of the actual native certificate.
public export
0 r252InterpreterCertificate :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {before, after : List name} -> (route : R252OrderRoute name before after) ->
  {initial, final : SystemState name key value world error} -> (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (output : R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises) ->
  r252InterpretLegacyRoute protocol nameEq keyEq route source blocks premises unique = Right output ->
  R252RequestedCertificate route (routePermutation output)
r252InterpreterCertificate protocol nameEq keyEq R252OrderDone source blocks premises unique _ Refl = R252RequestedDone
r252InterpreterCertificate {name} {key} {world} {error} {value} protocol nameEq keyEq {before} {after}
    (R252OrderNext middle rest) source blocks premises unique output returned =
  first (r248SelectLegacyAdjacent protocol nameEq keyEq before middle source blocks premises unique) Refl
  where
    0 first :
      (seen : Maybe (swap : AdjacentActorOrderSwap name before middle **
        safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises **
        OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety)) ->
      r248SelectLegacyAdjacent protocol nameEq keyEq before middle source blocks premises unique = seen ->
      R252RequestedCertificate (R252OrderNext middle rest) (routePermutation output)
    first Nothing chosen = case trans (sym stopped) returned of Refl impossible
      where
        0 stopped : r252InterpretLegacyRoute protocol nameEq keyEq (R252OrderNext middle rest) source blocks premises unique = Left R252RefusedHere
        stopped = rewrite chosen in Refl
    first (Just (swap ** safety ** step)) chosen =
      next (r252InterpretLegacyRoute protocol nameEq keyEq rest (blockSwapTrace step) (blockSwapBlocks step) (blockSwapPremises step)
        (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq step unique)) Refl
      where
        0 next : (seen : Either (R252RouteRefusal rest) (R252RouteOutput name key world error value protocol nameEq keyEq middle after
            (blockSwapTrace step) (blockSwapBlocks step) (blockSwapPremises step))) ->
          r252InterpretLegacyRoute protocol nameEq keyEq rest (blockSwapTrace step) (blockSwapBlocks step) (blockSwapPremises step)
            (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq step unique) = seen ->
          R252RequestedCertificate (R252OrderNext middle rest) (routePermutation output)
        next (Left refusal) continued = case trans (sym stopped) returned of Refl impossible
          where
            0 stopped : r252InterpretLegacyRoute protocol nameEq keyEq (R252OrderNext middle rest) source blocks premises unique =
              Left (R252RefusedLater refusal)
            stopped = rewrite chosen in rewrite continued in Refl
        next (Right (R252ReachedRoute perm reachedEnd reached reachedBlocks reachedPremises reachedUnique realized)) continued =
          finish output (trans (sym emitted) returned)
          where
            0 emitted : r252InterpretLegacyRoute protocol nameEq keyEq (R252OrderNext middle rest) source blocks premises unique =
              Right (R252ReachedRoute (ActorPermutationStep swap perm) reachedEnd reached reachedBlocks reachedPremises reachedUnique
                (OperationalActorStep swap perm blocks premises safety step realized))
            emitted = rewrite chosen in rewrite continued in Refl

            0 finish : (candidate : R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises) ->
              Right (R252ReachedRoute (ActorPermutationStep swap perm) reachedEnd reached reachedBlocks reachedPremises reachedUnique
                (OperationalActorStep swap perm blocks premises safety step realized)) =
                the (Either (R252RouteRefusal (R252OrderNext middle rest)) _) (Right candidate) ->
              R252RequestedCertificate (R252OrderNext middle rest) (routePermutation candidate)
            finish _ Refl = R252RequestedStep (r252InterpreterCertificate protocol nameEq keyEq rest (blockSwapTrace step)
              (blockSwapBlocks step) (blockSwapPremises step)
              (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq step unique)
              (R252ReachedRoute perm reachedEnd reached reachedBlocks reachedPremises reachedUnique realized) continued)
