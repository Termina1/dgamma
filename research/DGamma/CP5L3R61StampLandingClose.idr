module DGamma.CP5L3R61StampLandingClose

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R58AdvanceSplit
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R60LandingCapture
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R61Evaluated
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Lands
import DGamma.CP5L3R60Unload
import DGamma.CP5L3R61CaptureInstalled
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Locate the first close reached from the landing, and transport the
||| same Begin stamp through the exact landing and installed suffix.
public export
0 l3r61StampLandingClose :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {priorUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (located : LocatedActionOccurrence (LAdvance actor) whole) ->
  (native : L3R60LandingCapture nameEq keyEq actor (actionBeforeState located) (actionAfterState located) component parent bit table priorUndo view step rest) ->
  (0 edge : locatedTransition located = Fired nameEq keyEq (LAdvance actor) LDivertTag (landingChecked native)) ->
  (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located)) ->
  (pickedClose : FirstClosingResult name key world error value nameEq keyEq actor (afterActionOccurrence located)) ->
  (closingLabel : L3R60Unload whole **
    (unloadActor closingLabel = actor,
     actionBeforeState (unloadAt closingLabel) = closingBefore pickedClose,
     actionAfterState (unloadAt closingLabel) = closingAfter pickedClose,
     locatedActionOrdinal (episodeBegin (unloadEpisode closingLabel)) = locatedActionOrdinal (episodeBegin stamp)))
l3r61StampLandingClose {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {last} {whole}
    {component} {priorUndo} {view} {step} {rest} located native edge stamp pickedClose =
  (MkL3R60Unload nameEq keyEq actor closingAt (firstClosingStep pickedClose) Refl closingStamp ** (Refl, Refl, Refl, Refl))
  where
    0 throughLanding : Transitions (actionBeforeState located) (closingBefore pickedClose)
    throughLanding = MoreTransitions (locatedTransition located) (traceBeforeFirstClosing pickedClose)

    0 throughInstalled : InstalledTrace name key world error value nameEq keyEq actor throughLanding
    throughInstalled = replace {p = \hop => InstalledTrace name key world error value nameEq keyEq actor
        (MoreTransitions hop (traceBeforeFirstClosing pickedClose))} (sym edge)
      (InstalledStep (LAdvance actor) LDivertTag (landingChecked native) (traceBeforeFirstClosing pickedClose)
        (l3r61CaptureInstalled (L3R61Landing nameEq keyEq actor located component view step rest priorUndo native edge))
        (beforeClosingInstalled pickedClose))

    0 closingDecomposition : appendTransitions (appendTransitions (beforeActionOccurrence located) throughLanding)
      (MoreTransitions (unloadTransition (firstClosingStep pickedClose)) (traceAfterFirstClosing pickedClose)) = whole
    closingDecomposition = trans (appendTransitionsAssociative (beforeActionOccurrence located) throughLanding
      (MoreTransitions (unloadTransition (firstClosingStep pickedClose)) (traceAfterFirstClosing pickedClose)))
      (trans (cong (\tail => appendTransitions (beforeActionOccurrence located) (MoreTransitions (locatedTransition located) tail))
        (closingSplit pickedClose)) (actionOccurrenceDecomposition located))

    0 closingAt : LocatedActionOccurrence (LUnload actor) whole
    closingAt = MkLocatedActionOccurrence (closingBefore pickedClose) (closingAfter pickedClose)
      (appendTransitions (beforeActionOccurrence located) throughLanding) (unloadTransition (firstClosingStep pickedClose))
      (traceAfterFirstClosing pickedClose) Refl closingDecomposition

    0 closingStamp : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence closingAt)
    closingStamp = MkL3R60EpisodeOrigin (episodeBegin stamp) (episodeBeginCheck stamp) (episodeBeginEdge stamp)
      (appendTransitions (episodeInside stamp) throughLanding)
      (appendInstalledTrace (episodeInside stamp) throughLanding (episodeInsideInstalled stamp) throughInstalled)
      (trans (sym (appendTransitionsAssociative (beforeActionOccurrence (episodeBegin stamp))
        (MoreTransitions (locatedTransition (episodeBegin stamp)) (episodeInside stamp)) throughLanding))
        (cong (\leading => appendTransitions leading throughLanding) (episodePrefixSplit stamp)))
