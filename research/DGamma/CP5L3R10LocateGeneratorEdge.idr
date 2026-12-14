module DGamma.CP5L3R10LocateGeneratorEdge

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Refine the exact native edge occurrence used by an effect generator into
||| an action location, retaining its checked rule tag.
public export
0 l3r10LocateGeneratorEdge :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end, before, afterState : SystemState name key value world error} ->
  (step : Transition before afterState) -> (tape : Transitions first end) -> OccursIn step tape ->
  (occurred : LocatedActionOccurrence (transitionAction step) tape **
    transitionTag (locatedTransition occurred) = transitionTag step)
l3r10LocateGeneratorEdge step NoTransitions OccursHere impossible
l3r10LocateGeneratorEdge step NoTransitions (OccursLater _) impossible
l3r10LocateGeneratorEdge {before} {afterState} step (MoreTransitions _ tail) OccursHere =
  (MkLocatedActionOccurrence before afterState NoTransitions step tail Refl Refl ** Refl)
l3r10LocateGeneratorEdge step (MoreTransitions head tail) (OccursLater later) =
  case l3r10LocateGeneratorEdge step tail later of
    (MkLocatedActionOccurrence sourceCut targetCut earlier event suffix actionExact split ** tagExact) =>
      (MkLocatedActionOccurrence sourceCut targetCut (MoreTransitions head earlier) event suffix actionExact
        (cong (MoreTransitions head) split) ** tagExact)
