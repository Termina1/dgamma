module DGamma.R258ClassifyBodyHead

import DGamma.Calculus
import DGamma.CP3
import DGamma.R258BodyHead
import DGamma.R258ClassifyForcedHead
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect ActorWithForcedRoots even when the owner core itself is not
||| legacy. Classifying this head does not assert replay eligibility.
public export
0 r258ClassifyBodyHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner : name} ->
  {first, final : SystemState name key value world error} -> {body : Transitions first final} ->
  ActorLifecycleOnly nameEq owner body -> R258BodyHead nameEq owner body
r258ClassifyBodyHead (ActorWithoutForcedRoots core grammar) = R258BareCore core grammar
r258ClassifyBodyHead (ActorWithForcedRoots core grammar NoTransitions _) = R258EmptyBundle core grammar
r258ClassifyBodyHead (ActorWithForcedRoots core grammar (MoreTransitions step rest) ordered) =
  R258NonemptyBundle core grammar step rest ordered (r258ClassifyForcedHead ordered)
