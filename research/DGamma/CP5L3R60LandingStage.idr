module DGamma.CP5L3R60LandingStage

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R51OccursAfterAppend
import DGamma.CP5L3R60LandingCapture
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Supply the actual Equation-54 generator for the landing success. Its
||| head is the physically executed head, not a future reachable suffix.
public export
0 l3r60LandingStage :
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
  (0 edgeExact : locatedTransition located = Fired nameEq keyEq (LAdvance actor) LDivertTag (landingChecked native)) ->
  IteratorStage name key world error value actor whole
l3r60LandingStage {nameEq} {keyEq} {actor} {whole} {component} {parent} {bit} {table} {priorUndo} {view} {step} {rest}
    located native edgeExact =
  StageFromAdvance nameEq keyEq actor LDivertTag (landingChecked native)
    (replace {p = \edge => OccursIn edge whole} edgeExact
      (replace {p = OccursIn (locatedTransition located)} (actionOccurrenceDecomposition located)
        (l3r51OccursAfterAppend (beforeActionOccurrence located)
          (MoreTransitions (locatedTransition located) (afterActionOccurrence located)) OccursHere)))
    (MkFiber component parent bit table (Reloading (step :: rest) priorUndo view))
    (landingSource native) (step :: rest) priorUndo view Refl step rest SuffixHere
