module DGamma.CP5L3R61TerminalLandingBlock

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
import DGamma.CP5L3R61UnloadingTail
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the terminal captured singleton and its literal pre-Unload row
||| from the native landing and the exact installed continuation. The
||| continuation contributes foreign moves/control bridges, no callback.
public export
0 l3r61TerminalLandingBlock :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, terminal, last : SystemState name key value world error} -> {whole : Transitions first last} ->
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
  (insideTail : Transitions (actionAfterState located) terminal) ->
  (remaining : Transitions terminal last) ->
  (0 tailSplit : appendTransitions insideTail remaining = afterActionOccurrence located) ->
  InstalledTrace name key world error value nameEq keyEq actor insideTail ->
  (endBit : Bool **
    (lookupFiber @{nameEq} actor (registry terminal) = Just (MkFiber component parent endBit (localTable (stageAfter (landingYield native)))
      (Unloading (pushLocalUndo @{keyEq} (componentProvisions component) priorUndo (stageInverse (landingYield native))) view Nothing)),
     L3R61CapturedBlock nameEq keyEq actor whole (locatedActionOrdinal (episodeBegin stamp)) component terminal
       (actionBeforeState located) priorUndo (pushLocalUndo @{keyEq} (componentProvisions component) priorUndo (stageInverse (landingYield native)))
       [MkL3R61Forward nameEq keyEq actor component view step rest located priorUndo
         (L3R61Landing nameEq keyEq actor located component view step rest priorUndo native edge) stamp]))
l3r61TerminalLandingBlock {nameEq} {keyEq} {actor} {component} {parent} {bit} {priorUndo} {view} {step} {rest}
    located native edge stamp insideTail remaining tailSplit installed =
  case l3r61UnloadingTail nameEq keyEq actor
      (appendTransitions (beforeActionOccurrence located) (MoreTransitions (locatedTransition located) NoTransitions))
      remaining (l3r58AdvanceSplit (beforeActionOccurrence located) (locatedTransition located) (appendTransitions insideTail remaining)
        (trans (cong (\suffix => appendTransitions (beforeActionOccurrence located) (MoreTransitions (locatedTransition located) suffix)) tailSplit)
          (actionOccurrenceDecomposition located))) installed component parent bit (localTable (stageAfter (landingYield native)))
      (pushLocalUndo @{keyEq} (componentProvisions component) priorUndo (stageInverse (landingYield native))) view Nothing (landingDestination native) of
    (endBit ** (found, path)) => (endBit ** (found,
      L3R61CapturedStep nameEq keyEq actor _ (locatedActionOrdinal (episodeBegin stamp)) component _
        located (L3R61Landing nameEq keyEq actor located component view step rest priorUndo native edge)
        stamp Refl (\_ => Refl) L3R56Stay
        (L3R61CapturedDone nameEq keyEq actor _ (locatedActionOrdinal (episodeBegin stamp)) component _ path)))
