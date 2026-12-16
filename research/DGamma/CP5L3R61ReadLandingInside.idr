module DGamma.CP5L3R61ReadLandingInside

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R60LandingCapture
import DGamma.CP5L3R61Capture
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

||| Lift an actual landing capture at the literal split of a closed episode. This yields
||| the very same Begin ordinal as the Unload read from the same episode;
||| it does not scan for the complete list of captures.
public export
0 l3r61ReadLandingInside :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {priorUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (located : LocatedClosedEpisode name key world error value nameEq keyEq actor whole) ->
  (insidePrior : Transitions (closedStartState (locatedEpisode located)) before) ->
  (native : L3R60LandingCapture nameEq keyEq actor before afterState component parent bit table priorUndo view step rest) ->
  (insideLater : Transitions afterState (lastInstalledState (locatedEpisode located))) ->
  (0 split : appendTransitions insidePrior (MoreTransitions
    (Fired nameEq keyEq (LAdvance actor) LDivertTag (landingChecked native)) insideLater) = closedInside (locatedEpisode located)) ->
  (label : L3R61Forward whole **
    (forwardActor label = actor,
     locatedActionOrdinal (episodeBegin (forwardEpisode label)) =
       locatedActionOrdinal (episodeBegin (unloadEpisode (l3r60ReadClosedUnload located)))))
l3r61ReadLandingInside {nameEq} {keyEq} {actor} {whole} {component} {priorUndo} {view} {step} {rest}
    (MkLocatedClosedEpisode pre afterClose prior closed later outerSplit) insidePrior native insideLater split =
  (MkL3R61Forward nameEq keyEq actor component view step rest occurrence priorUndo
    (L3R61Landing nameEq keyEq actor occurrence component view step rest priorUndo native Refl) stamp ** (Refl, Refl))
  where
    0 occurrence : LocatedActionOccurrence (LAdvance actor) whole
    occurrence = l3r60LocateInsideClosed (MkLocatedClosedEpisode pre afterClose prior closed later outerSplit)
      insidePrior (Fired nameEq keyEq (LAdvance actor) LDivertTag (landingChecked native)) insideLater split (LAdvance actor) Refl

    0 stamp : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence occurrence)
    stamp = l3r60StampInsideClosed (MkLocatedClosedEpisode pre afterClose prior closed later outerSplit)
      insidePrior (Fired nameEq keyEq (LAdvance actor) LDivertTag (landingChecked native)) insideLater split (LAdvance actor) Refl
