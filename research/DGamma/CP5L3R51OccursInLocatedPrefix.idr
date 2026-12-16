module DGamma.CP5L3R51OccursInLocatedPrefix

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R51OccursAfterAppend
import DGamma.CP5L3R51OccursBeforeAppend
import DGamma.Metatheory

%default total
%unbound_implicits off

||| The measured segment is the suffix of this exact located prefix.
||| Hence every generator occurrence belongs to the stage's own tape.
public export
0 l3r51OccursInLocatedPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last, source, a, b : SystemState name key value world error} ->
  {trace : Transitions first last} -> {action : Action name key value world error} ->
  (located : LocatedActionOccurrence action trace) ->
  (prior : Transitions first source) ->
  (span : Transitions source (actionBeforeState located)) ->
  (0 split : appendTransitions prior span = beforeActionOccurrence located) ->
  (edge : Transition a b) -> OccursIn edge span -> OccursIn edge trace
l3r51OccursInLocatedPrefix located prior span split edge occurs =
  replace {p = OccursIn edge} (actionOccurrenceDecomposition located)
    (l3r51OccursBeforeAppend (beforeActionOccurrence located)
      (MoreTransitions (locatedTransition located) (afterActionOccurrence located))
      (replace {p = OccursIn edge} split (l3r51OccursAfterAppend prior span occurs)))
