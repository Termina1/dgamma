module DGamma.R264LocatedHead

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Produce a checked occurrence coordinate for this particular native
||| head. There is no search by raw name or by action label.
public export
0 r264LocatedHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, next, final : SystemState name key value world error} ->
  {action : Action name key value world error} ->
  (edge : Transition before next) -> (rest : Transitions next final) ->
  transitionAction edge = action -> LocatedActionOccurrence action (MoreTransitions edge rest)
r264LocatedHead {before} {next} edge rest request =
  MkLocatedActionOccurrence before next NoTransitions edge rest request Refl
