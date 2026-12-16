module DGamma.CP5L3R52BoundaryTail

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R51OriginalSpan
import DGamma.CP5L3R52CancelPhysicalPrefix
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Factor the native installed suffix at the R51 actual prior boundary.
||| Its tail consists of the same intervening frames, yield, and residual.
public export
0 l3r52BoundaryTail :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  (opening : LastOpeningResult name key world error value nameEq keyEq actor tape) ->
  (occurrence : LocatedActionOccurrence (LAdvance actor) tape) -> {offset : Nat} ->
  (span : L3R51OriginalSpan component view opening (beforeActionOccurrence occurrence) offset) ->
  (following : Transitions (originalAnchor span) last **
    appendTransitions (fromActualOpening span) following = traceAfterLastOpening opening)
l3r52BoundaryTail opening occurrence span =
  (appendTransitions (interveningTape span) (MoreTransitions (locatedTransition occurrence) (afterActionOccurrence occurrence)) **
    prove (MoreTransitions (locatedTransition occurrence) (afterActionOccurrence occurrence)))
  where
    0 prove : (remaining : Transitions (actionBeforeState occurrence) last) ->
      {auto 0 exact : remaining = MoreTransitions (locatedTransition occurrence) (afterActionOccurrence occurrence)} ->
      appendTransitions (fromActualOpening span) (appendTransitions (interveningTape span) remaining) = traceAfterLastOpening opening
    prove remaining {exact} =
      l3r52CancelPhysicalPrefix (MoreTransitions (beginTransition (lastOpeningStep opening)) NoTransitions)
        (appendTransitions (fromActualOpening span) (appendTransitions (interveningTape span) remaining))
        (traceAfterLastOpening opening)
        (l3r52CancelPhysicalPrefix (traceBeforeLastOpening opening)
          (MoreTransitions (beginTransition (lastOpeningStep opening))
            (appendTransitions (fromActualOpening span) (appendTransitions (interveningTape span) remaining)))
          (MoreTransitions (beginTransition (lastOpeningStep opening)) (traceAfterLastOpening opening))
          (trans (sym (appendTransitionsAssociative (traceBeforeLastOpening opening)
            (MoreTransitions (beginTransition (lastOpeningStep opening)) (fromActualOpening span))
            (appendTransitions (interveningTape span) remaining)))
            (trans (sym (appendTransitionsAssociative
              (appendTransitions (traceBeforeLastOpening opening)
                (MoreTransitions (beginTransition (lastOpeningStep opening)) (fromActualOpening span)))
              (interveningTape span) remaining))
              (trans (cong (\prior => appendTransitions prior remaining) (originalPrefixSplit span))
                (trans (cong (appendTransitions (beforeActionOccurrence occurrence)) exact)
                  (trans (actionOccurrenceDecomposition occurrence) (sym (openingSplit opening))))))))
