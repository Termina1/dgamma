module DGamma.CP5L3R10NativeActionCut

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3

%default total
%unbound_implicits off

||| Expose one complete dependent cut, not a reconstruction from an action
||| word. Unlike a readback proof, the body reduces on a closed indexed tape.
public export
0 l3r10NativeActionCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} ->
  (site : Nat) -> (tape : Transitions initial finalState) ->
  Maybe (action : Action name key value world error **
    occurrence : LocatedActionOccurrence action tape ** locatedActionOrdinal occurrence = site)
l3r10NativeActionCut site NoTransitions = Nothing
l3r10NativeActionCut Z (MoreTransitions {first} {middle} step tail) =
  Just (transitionAction step ** MkLocatedActionOccurrence first middle NoTransitions step tail Refl Refl ** Refl)
l3r10NativeActionCut (S site) (MoreTransitions step tail) =
  case l3r10NativeActionCut site tail of
    Nothing => Nothing
    Just (action ** (MkLocatedActionOccurrence before afterState earlier event suffix exact split ** ordinal)) =>
      Just (action ** MkLocatedActionOccurrence before afterState (MoreTransitions step earlier) event suffix exact
        (cong (MoreTransitions step) split) ** cong S ordinal)
