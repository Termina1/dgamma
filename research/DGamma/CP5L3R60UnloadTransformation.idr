module DGamma.CP5L3R60UnloadTransformation

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R51OccursAfterAppend
import DGamma.CP5L3R60Unload
import DGamma.Metatheory

%default total
%unbound_implicits off

||| The generated closing map uses the original checked origin and the
||| exact occurrence in the full tape, even at a new projected input.
public export
0 l3r60UnloadTransformation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (label : L3R60Unload whole) ->
  TraceEffectTransformation name key world error value (unloadActor label) whole
l3r60UnloadTransformation {whole} label = TraceGenerator
  (ActualForwardGenerator (actionBeforeState (unloadAt label)) (actionAfterState (unloadAt label))
    (unloadNameEq label) (unloadKeyEq label) (LUnload (unloadActor label)) LUnloadTag
    (unloadEquation (unloadNative label))
    (replace {p = \edge => OccursIn edge whole} (unloadEdge label)
      (replace {p = OccursIn (locatedTransition (unloadAt label))} (actionOccurrenceDecomposition (unloadAt label))
        (l3r51OccursAfterAppend (beforeActionOccurrence (unloadAt label))
          (MoreTransitions (locatedTransition (unloadAt label)) (afterActionOccurrence (unloadAt label))) OccursHere))) Refl)
