module DGamma.R259LastSiteHasNoTail

import DGamma.Calculus
import DGamma.CP3
import DGamma.R236NativeTape
import DGamma.R239PhysicalTail
import Data.Nat

%default total
%unbound_implicits off

public export
0 r259LastSiteHasNoTail : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} ->
  (tape : Transitions initial final) -> {request : Action name key value world error} -> {tag : RuleTag} -> {position : Nat} ->
  (site : R239MeasuredSite request tag position tape) -> transitionCount tape = S position ->
  transitionCount (afterActionOccurrence (actualOccurrence site)) = Z
r259LastSiteHasNoTail tape site wholeLength = unsucc (cancel (locatedActionOrdinal (actualOccurrence site))
  (S (transitionCount (afterActionOccurrence (actualOccurrence site)))) (S Z)
  (trans (sym observedLength) (trans wholeLength
    (trans (cong S (sym (actualOrdinal site))) (sym (oneAtEnd (locatedActionOrdinal (actualOccurrence site))))))))
  where
    0 observedLength : transitionCount tape = locatedActionOrdinal (actualOccurrence site) +
      S (transitionCount (afterActionOccurrence (actualOccurrence site)))
    observedLength = trans (cong transitionCount (sym (actionOccurrenceDecomposition (actualOccurrence site))))
      (r236NativeAppendCount (beforeActionOccurrence (actualOccurrence site))
        (MoreTransitions (locatedTransition (actualOccurrence site)) (afterActionOccurrence (actualOccurrence site))))

    0 unsucc : {a, b : Nat} -> S a = S b -> a = b
    unsucc Refl = Refl

    0 cancel : (front, a, b : Nat) -> front + a = front + b -> a = b
    cancel Z _ _ same = same
    cancel (S front) a b same = cancel front a b (unsucc same)

    0 oneAtEnd : (front : Nat) -> front + 1 = S front
    oneAtEnd Z = Refl
    oneAtEnd (S front) = cong S (oneAtEnd front)
