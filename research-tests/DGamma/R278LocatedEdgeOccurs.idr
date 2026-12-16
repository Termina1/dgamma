module DGamma.R278LocatedEdgeOccurs

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4TerminalRecovery

%default total
%unbound_implicits off

||| Membership follows from the actual located prefix decomposition.
public export
0 r278LocatedEdgeOccurs :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {source : Transitions first last} ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action source) ->
  OccursIn (locatedTransition hit) source
r278LocatedEdgeOccurs (MkLocatedActionOccurrence _ _ earlier edge later labelled exact) =
  replace {p = OccursIn edge} exact (embed earlier edge later)
  where
    0 embed : {a, b, c, d : SystemState name key value world error} ->
      (prior : Transitions a b) -> (step : Transition b c) -> (tail : Transitions c d) ->
      OccursIn step (appendTransitions prior (MoreTransitions step tail))
    embed NoTransitions step tail = OccursHere
    embed (MoreTransitions _ rest) step tail = OccursLater (embed rest step tail)
