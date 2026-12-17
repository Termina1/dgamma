module DGamma.R263EmbedMeasured

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R236NativeTape
import DGamma.R239PhysicalTail
import DGamma.R240ActualOutcome

%default total
%unbound_implicits off

||| Embed one native segment site at its absolute ordinal, preserving
||| both labels and the exact segment's prefix and suffix in the tape.
public export
0 r263EmbedMeasured : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, first, last, final : SystemState name key value world error} ->
  (whole : Transitions initial final) -> (front : Transitions initial first) ->
  (segment : Transitions first last) -> (back : Transitions last final) ->
  appendTransitions front (appendTransitions segment back) = whole ->
  {request : Action name key value world error} -> {tag : RuleTag} -> {at : Nat} ->
  R239MeasuredSite request tag at segment -> R239MeasuredSite request tag (transitionCount front + at) whole
r263EmbedMeasured whole front segment back exact (MkR239MeasuredSite
    (MkLocatedActionOccurrence _ _ prior edge rest action located) ordinal rule) =
  r240MeasureLabelled whole (appendTransitions front prior) edge (appendTransitions rest back)
    (trans (appendTransitionsAssociative front prior (MoreTransitions edge (appendTransitions rest back)))
      (trans (cong (appendTransitions front)
        (trans (sym (appendTransitionsAssociative prior (MoreTransitions edge rest) back))
          (cong (\native => appendTransitions native back) located))) exact))
    action rule (trans (r236NativeAppendCount front prior) (cong (transitionCount front +) ordinal))
