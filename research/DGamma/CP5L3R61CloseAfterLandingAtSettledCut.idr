module DGamma.CP5L3R61CloseAfterLandingAtSettledCut

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R58AdvanceSplit
import DGamma.CP5L3R60LandingCapture
import DGamma.CP5L3R61CloseFromUnloading
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the real close and its pushed accumulator after a native landing
||| at a cut where the actor is no longer Unloading. The actor may have
||| a later installation there; the returned close is still the first.
public export
0 l3r61CloseAfterLandingAtSettledCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (located : LocatedActionOccurrence (LAdvance actor) whole) ->
  (native : L3R60LandingCapture nameEq keyEq actor (actionBeforeState located) (actionAfterState located) component parent bit table undo view step rest) ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  (0 ended : unloadingEndpoint @{nameEq} actor last = False) ->
  (pickedClose : FirstClosingResult name key world error value nameEq keyEq actor (afterActionOccurrence located) **
   endBit : Bool ** lookupFiber @{nameEq} actor (registry (closingBefore pickedClose)) =
     Just (MkFiber component parent endBit (localTable (stageAfter (landingYield native)))
       (Unloading (pushLocalUndo @{keyEq} (componentProvisions component) undo (stageInverse (landingYield native))) view Nothing)))
l3r61CloseAfterLandingAtSettledCut {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {component} {parent} {bit} {undo} {view}
    located native aligned ended =
  case alignedAppendSplit (appendTransitions (beforeActionOccurrence located) (MoreTransitions (locatedTransition located) NoTransitions))
      (afterActionOccurrence located) (replace {p = AlignedTransitions name key world error value nameEq keyEq}
        (sym (l3r58AdvanceSplit (beforeActionOccurrence located) (locatedTransition located) (afterActionOccurrence located)
          (actionOccurrenceDecomposition located))) aligned) of
    (_, afterAligned) => l3r61CloseFromUnloading nameEq keyEq actor (afterActionOccurrence located) afterAligned
      component parent bit (localTable (stageAfter (landingYield native)))
      (pushLocalUndo @{keyEq} (componentProvisions component) undo (stageInverse (landingYield native)))
      view Nothing (landingDestination native) ended
