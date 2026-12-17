module DGamma.CP5L3R61ReadLandingReturn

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
import DGamma.CP5L3R61TerminalLandingBlock
import DGamma.CP5L3R61FirstCloseAfterLanding
import DGamma.CP5L3R61CaptureInstalled
import DGamma.CP5L3R61ReadStamp
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| On the original, derive both the current Begin and the first actual
||| close after this native landing, then read the terminal singleton and
||| its actual stored push at that close. The earlier capture inventory is
||| not supplied or claimed by this singleton producer.
public export
0 l3r61ReadLandingReturn :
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
  AlignedTransitions name key world error value nameEq keyEq whole ->
  (0 empty : bindings (registry first) = []) -> (0 uninstalled : installedAt @{nameEq} actor last = False) ->
  (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located) **
   pickedClose : FirstClosingResult name key world error value nameEq keyEq actor (afterActionOccurrence located) **
   endBit : Bool **
    (lookupFiber @{nameEq} actor (registry (closingBefore pickedClose)) = Just (MkFiber component parent endBit (localTable (stageAfter (landingYield native)))
      (Unloading (pushLocalUndo @{keyEq} (componentProvisions component) priorUndo (stageInverse (landingYield native))) view Nothing)),
     L3R61CapturedBlock nameEq keyEq actor whole (locatedActionOrdinal (episodeBegin stamp)) component (closingBefore pickedClose)
       (actionBeforeState located) priorUndo (pushLocalUndo @{keyEq} (componentProvisions component) priorUndo (stageInverse (landingYield native)))
       [MkL3R61Forward nameEq keyEq actor component view step rest located priorUndo
         (L3R61Landing nameEq keyEq actor located component view step rest priorUndo native edge) stamp]))
l3r61ReadLandingReturn {nameEq} {keyEq} {actor} {component} {priorUndo} {view} {step} {rest}
    located native edge aligned empty uninstalled =
  case l3r61ReadStamp nameEq keyEq actor located aligned empty
      (l3r61CaptureInstalled (L3R61Landing nameEq keyEq actor located component view step rest priorUndo native edge)) of
    stamp => case l3r61FirstCloseAfterLanding located native aligned uninstalled of
      pickedClose => case l3r61TerminalLandingBlock located native edge stamp (traceBeforeFirstClosing pickedClose)
          (MoreTransitions (unloadTransition (firstClosingStep pickedClose)) (traceAfterFirstClosing pickedClose))
          (closingSplit pickedClose) (beforeClosingInstalled pickedClose) of
        (endBit ** (found, captured)) => (stamp ** pickedClose ** endBit ** (found, captured))
