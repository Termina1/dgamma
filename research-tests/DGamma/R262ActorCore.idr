module DGamma.R262ActorCore

import DGamma.Calculus
import DGamma.CP3
import DGamma.R262ActivationBody
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the checked activation body enters this actor core. The first
||| pending root and everything after that root are outside this segment.
public export
0 r262ActorCore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, last : SystemState name key value world error} -> {body : Transitions first last} ->
  R262ActivationBody nameEq keyEq owner body -> ActorLifecycleCore nameEq owner body
r262ActorCore {nameEq} {keyEq} {owner} (R262CheckedFinish checked) =
  CoreLifecycleStep (Fired nameEq keyEq (LAdvance owner) LFinishTag checked) NoTransitions Refl Refl CoreLifecycleEnd
r262ActorCore {nameEq} {keyEq} {owner} (R262CheckedIter checked rest later) =
  CoreLifecycleStep (Fired nameEq keyEq (LAdvance owner) LIterTag checked) rest Refl Refl (r262ActorCore later)
