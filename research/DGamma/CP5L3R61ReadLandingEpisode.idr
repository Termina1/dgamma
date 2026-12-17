module DGamma.CP5L3R61ReadLandingEpisode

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
import DGamma.CP5L3R61ReadLandingReturn
import DGamma.CP5L3R61ReadOpeningForReloading
import DGamma.CP5L3R61PrependReloadingSpan
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the native captures of the actual episode ending in this landing.
||| Read the checked Begin and first Unload on the original. The installed
||| prefix to the landing source supplies exactly the earlier Iter captures
||| and the consumed component-program prefix, with no supplied block or plan.
public export
0 l3r61ReadLandingEpisode :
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
   endBit : Bool ** earlier : List (L3R61Forward whole) **
   consumed : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) **
    (componentProgram component = consumed ++ (step :: rest), length earlier = length consumed,
     lookupFiber @{nameEq} actor (registry (closingBefore pickedClose)) = Just (MkFiber component parent endBit (localTable (stageAfter (landingYield native)))
      (Unloading (pushLocalUndo @{keyEq} (componentProvisions component) priorUndo (stageInverse (landingYield native))) view Nothing)),
     L3R61CapturedBlock nameEq keyEq actor whole (locatedActionOrdinal (episodeBegin stamp)) component (closingBefore pickedClose)
       (actionAfterState (episodeBegin stamp)) id (pushLocalUndo @{keyEq} (componentProvisions component) priorUndo (stageInverse (landingYield native)))
       (earlier ++ [MkL3R61Forward nameEq keyEq actor component view step rest located priorUndo
         (L3R61Landing nameEq keyEq actor located component view step rest priorUndo native edge) stamp])))
l3r61ReadLandingEpisode {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {whole}
    {component} {parent} {bit} {table} {priorUndo} {view} {step} {rest} located native edge aligned empty uninstalled =
  case l3r61ReadLandingReturn located native edge aligned empty uninstalled of
    (stamp ** pickedClose ** endBit ** (found, terminalBlock)) =>
      case l3r61ReadOpeningForReloading stamp component parent view (landingSource native) of
        (seed ** opened) =>
          case l3r61PrependReloadingSpan nameEq keyEq actor
              (appendTransitions (beforeActionOccurrence (episodeBegin stamp)) (MoreTransitions (locatedTransition (episodeBegin stamp)) NoTransitions))
              (MoreTransitions (locatedTransition located) (afterActionOccurrence located))
              (trans (sym (appendTransitionsAssociative (appendTransitions (beforeActionOccurrence (episodeBegin stamp))
                (MoreTransitions (locatedTransition (episodeBegin stamp)) NoTransitions)) (episodeInside stamp)
                (MoreTransitions (locatedTransition located) (afterActionOccurrence located))))
                (trans (cong (\leading => appendTransitions leading (MoreTransitions (locatedTransition located) (afterActionOccurrence located)))
                  (trans (appendTransitionsAssociative (beforeActionOccurrence (episodeBegin stamp))
                    (MoreTransitions (locatedTransition (episodeBegin stamp)) NoTransitions) (episodeInside stamp)) (episodePrefixSplit stamp)))
                  (actionOccurrenceDecomposition located)))
              (episodeInsideInstalled stamp)
              (MkL3R60EpisodeOrigin (episodeBegin stamp) (episodeBeginCheck stamp) (episodeBeginEdge stamp) NoTransitions
                (InstalledEnd (installedTraceStart (episodeInsideInstalled stamp))) Refl) Refl
              component parent view False seed id (componentProgram component) opened (landingSource native) terminalBlock of
            (earlier ** consumed ** (program, count, block)) =>
              (stamp ** pickedClose ** endBit ** earlier ** consumed ** (program, count, found, block))
