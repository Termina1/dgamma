module DGamma.CP5L3R36NativeActionOccurs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Forget the location packet only after embedding its literal checked
||| edge at the physical split carried in that packet.
public export
0 l3r36NativeActionOccurs :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} ->
  {tape : Transitions first end} -> {op : Action name key value world error} ->
  LocatedActionOccurrence op tape -> ActionOccurs op tape
l3r36NativeActionOccurs {op} (MkLocatedActionOccurrence _ _ prior edge rest exact split) =
  replace {p = ActionOccurs op} split (atSplit prior edge rest exact)
  where
    0 atSplit : {start, current, middle : SystemState name key value world error} ->
      (before : Transitions start current) -> (here : Transition current middle) ->
      (after : Transitions middle end) -> transitionAction here = op ->
      ActionOccurs op (appendTransitions before (MoreTransitions here after))
    atSplit NoTransitions here after exact = ActionOccursHere here after exact
    atSplit (MoreTransitions earlier remaining) here after exact =
      ActionOccursLater earlier (appendTransitions remaining (MoreTransitions here after))
        (atSplit remaining here after exact)
