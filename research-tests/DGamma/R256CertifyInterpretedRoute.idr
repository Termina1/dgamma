module DGamma.R256CertifyInterpretedRoute

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R252OrderRoute
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import DGamma.R256InterpretSemanticRoute
import DGamma.R256LegacyObstruction
import DGamma.R256PrependRouteOutput
import DGamma.R256SelectionFailure
import DGamma.R256SelectSemanticAdjacent
import DGamma.R256SemanticCertificate
import DGamma.R256SemanticRouteStepExact
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Conversely, extract the structural certificate from any exact successful
||| interpreter result, by observing its actual selection and recursive call.
public export
0 r256CertifyInterpretedRoute :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {before, after : List name} -> (route : R252OrderRoute name before after) ->
  {initial, final : SystemState name key value world error} -> (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (output : R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises) ->
  r256InterpretSemanticRoute protocol nameEq keyEq route source blocks premises unique = Right output ->
  R256SemanticCertificate protocol nameEq keyEq route source blocks premises unique output
r256CertifyInterpretedRoute protocol nameEq keyEq R252OrderDone source blocks premises unique _ Refl = R256SemanticDone
r256CertifyInterpretedRoute {name} {key} {world} {error} {value} protocol nameEq keyEq {before} {after}
    (R252OrderNext middle rest) source blocks premises unique output returned =
  select (r256SelectSemanticAdjacent protocol nameEq keyEq before middle source blocks premises unique) Refl
  where
    0 select :
      (seen : Either (R256SelectionFailure (AdjacentActorOrderSwap name before middle)
        (actor : name ** member : Elem actor before ** R256LegacyObstruction (blockBody (decomposedBlock blocks actor member))))
        (swap : AdjacentActorOrderSwap name before middle **
         safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises **
         OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety)) ->
      r256SelectSemanticAdjacent protocol nameEq keyEq before middle source blocks premises unique = seen ->
      R256SemanticCertificate protocol nameEq keyEq (R252OrderNext middle rest) source blocks premises unique output
    select (Left refusal) chosen = case trans (sym stopped) returned of Refl impossible
      where
        0 stopped : r256InterpretSemanticRoute protocol nameEq keyEq (R252OrderNext middle rest) source blocks premises unique = Left R252RefusedHere
        stopped = rewrite chosen in Refl
    select (Right (swap ** safety ** step)) chosen =
      continue (r256InterpretSemanticRoute protocol nameEq keyEq rest (blockSwapTrace step) (blockSwapBlocks step) (blockSwapPremises step)
        (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq step unique)) Refl
      where
        0 continue : (seen : Either (R252RouteRefusal rest) (R252RouteOutput name key world error value protocol nameEq keyEq middle after
            (blockSwapTrace step) (blockSwapBlocks step) (blockSwapPremises step))) ->
          r256InterpretSemanticRoute protocol nameEq keyEq rest (blockSwapTrace step) (blockSwapBlocks step) (blockSwapPremises step)
            (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq step unique) = seen ->
          R256SemanticCertificate protocol nameEq keyEq (R252OrderNext middle rest) source blocks premises unique output
        continue (Left refusal) exact = case trans (sym stopped) returned of Refl impossible
          where
            0 stopped : r256InterpretSemanticRoute protocol nameEq keyEq (R252OrderNext middle rest) source blocks premises unique = Left (R252RefusedLater refusal)
            stopped = rewrite chosen in rewrite exact in Refl
        continue (Right suffix) exact = transfer output
          (trans (sym (r256SemanticRouteStepExact protocol nameEq keyEq rest source blocks premises unique swap safety step suffix chosen exact)) returned)
          where
            0 transfer : (candidate : R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises) ->
              the (Either (R252RouteRefusal (R252OrderNext middle rest)) _) (Right (r256PrependRouteOutput swap safety step suffix)) = Right candidate ->
              R256SemanticCertificate protocol nameEq keyEq (R252OrderNext middle rest) source blocks premises unique candidate
            transfer _ Refl = R256SemanticStep swap safety step chosen
              (r256CertifyInterpretedRoute protocol nameEq keyEq rest (blockSwapTrace step) (blockSwapBlocks step) (blockSwapPremises step)
                (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq step unique) suffix exact)
