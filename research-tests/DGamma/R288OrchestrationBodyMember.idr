module DGamma.R288OrchestrationBodyMember

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R279BodyOrchestrationAt

%default total
%unbound_implicits off

||| Forget the core/bundle distinction of the actual original role, not
||| its edge. Both injections land in the original strict body.
public export
0 r288OrchestrationBodyMember :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, sourceLast, a, b : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source} ->
  {edge : Transition a b} -> R279BodyOrchestrationAt block edge -> OccursIn edge (blockBody block)
r288OrchestrationBodyMember {name} {key} {world} {error} {value} {edge} role =
  replace {p = OccursIn edge} (originalBodyExact role) $
    case orchestrationOrigin role of
      Left (member, _) => fromCore (originalCore role) (originalBundle role) member
      Right (member, _) => fromBundle (originalCore role) (originalBundle role) member
  where
    0 fromCore : {x, y, z : SystemState name key value world error} ->
      (front : Transitions x y) -> (tail : Transitions y z) ->
      OccursIn edge front -> OccursIn edge (appendTransitions front tail)
    fromCore (MoreTransitions _ _) _ OccursHere = OccursHere
    fromCore (MoreTransitions _ rest) tail (OccursLater member) = OccursLater (fromCore rest tail member)

    0 fromBundle : {x, y, z : SystemState name key value world error} ->
      (front : Transitions x y) -> (tail : Transitions y z) ->
      OccursIn edge tail -> OccursIn edge (appendTransitions front tail)
    fromBundle NoTransitions _ member = member
    fromBundle (MoreTransitions _ rest) tail member = OccursLater (fromBundle rest tail member)
