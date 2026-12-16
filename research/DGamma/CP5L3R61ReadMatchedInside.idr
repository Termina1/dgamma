module DGamma.CP5L3R61ReadMatchedInside

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R60LocateInsideClosed
import DGamma.CP5L3R60ReadClosedUnload
import DGamma.CP5L3R60StampInsideClosed
import DGamma.CP5L3R60Unload
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift one actual Iter/Finish capture from the closed interior. This yields
||| the very same Begin ordinal as the Unload read from the same episode;
||| it does not scan for the complete list of captures.
public export
0 l3r61ReadMatchedInside :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (located : LocatedClosedEpisode name key world error value nameEq keyEq actor whole) ->
  (insidePrior : Transitions (closedStartState (locatedEpisode located)) before) ->
  (edge : Transition before afterState) ->
  (insideLater : Transitions afterState (lastInstalledState (locatedEpisode located))) ->
  (0 split : appendTransitions insidePrior (MoreTransitions edge insideLater) = closedInside (locatedEpisode located)) ->
  (priorUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  L3R48NativeYield nameEq keyEq actor edge component view step rest priorUndo ->
  (label : L3R61Forward whole **
    (forwardActor label = actor,
     locatedActionOrdinal (episodeBegin (forwardEpisode label)) =
       locatedActionOrdinal (episodeBegin (unloadEpisode (l3r60ReadClosedUnload located)))))
l3r61ReadMatchedInside {nameEq} {keyEq} {actor} {whole} {component} {view} {step} {rest}
    (MkLocatedClosedEpisode pre afterClose prior closed later outerSplit) insidePrior edge insideLater split priorUndo native =
  (MkL3R61Forward nameEq keyEq actor component view step rest occurrence priorUndo
    (L3R61Matched nameEq keyEq actor occurrence component view step rest priorUndo native)
    (l3r60StampInsideClosed (MkLocatedClosedEpisode pre afterClose prior closed later outerSplit)
      insidePrior edge insideLater split (LAdvance actor) (trans (cong transitionAction (nativeEdgeExact native)) Refl)) ** (Refl, Refl))
  where
    0 occurrence : LocatedActionOccurrence (LAdvance actor) whole
    occurrence = l3r60LocateInsideClosed (MkLocatedClosedEpisode pre afterClose prior closed later outerSplit)
      insidePrior edge insideLater split (LAdvance actor) (trans (cong transitionAction (nativeEdgeExact native)) Refl)
