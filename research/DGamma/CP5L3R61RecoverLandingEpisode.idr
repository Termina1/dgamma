module DGamma.CP5L3R61RecoverLandingEpisode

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
import DGamma.CP5L3R60Unload
import DGamma.CP5L3R60UnloadTransformation
import DGamma.CP5L3R61ReadLandingEpisode
import DGamma.CP5L3R61RecoverCapturedBlock
import DGamma.CP5L3R61Run
import DGamma.CP5L3R61StampLandingClose
import DGamma.Metatheory
import Data.DPair
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| On a located actual successful landing with a later uninstalled cut,
||| produce the entire isolated episode run from the real empty origin and
||| recover that origin by its actual first Unload. Neither the earlier word,
||| the terminal native accumulator, nor the physical close is supplied.
public export
0 l3r61RecoverLandingEpisode :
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
  TraceIndependent name key world error value keyEq whole ->
  (0 empty : bindings (registry first) = []) -> (0 uninstalled : installedAt @{nameEq} actor last = False) ->
  (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located) **
   pickedClose : FirstClosingResult name key world error value nameEq keyEq actor (afterActionOccurrence located) **
   earlier : List (L3R61Forward whole) **
   consumed : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) **
   image : EffectState name key value world ** restored : EffectState name key value world **
    (componentProgram component = consumed ++ (step :: rest), length earlier = length consumed,
     L3R61Run whole (earlier ++ [MkL3R61Forward nameEq keyEq actor component view step rest located priorUndo
       (L3R61Landing nameEq keyEq actor located component view step rest priorUndo native edge) stamp])
       (projectEffectState @{nameEq} first) image,
     runTraceEffectTransformation (l3r60UnloadTransformation ((l3r61StampLandingClose located native edge stamp pickedClose).fst)) image = Just restored,
     EffectStateRelated keyEq restored (projectEffectState @{nameEq} first)))
l3r61RecoverLandingEpisode located native edge aligned independent empty uninstalled =
  case l3r61ReadLandingEpisode located native edge aligned empty uninstalled of
    (stamp ** pickedClose ** endBit ** earlier ** consumed ** (program, count, found, block)) =>
      case l3r61RecoverCapturedBlock ((l3r61StampLandingClose located native edge stamp pickedClose).fst)
          empty aligned independent block found of
        (image ** restored ** (word, undone, related)) =>
          (stamp ** pickedClose ** earlier ** consumed ** image ** restored ** (program, count, word, undone, related))
