module DGamma.R260HeadFromMeasured

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R239PhysicalTail
import DGamma.R240ActualOutcome
import DGamma.R240SealedHead
import DGamma.R260SameMeasuredLabels
import Data.Nat

%default total
%unbound_implicits off

||| Inspect the actual suffix at the cut. A measured site one cell after
||| the root forces a head there and determines both its literal labels.
public export
0 r260HeadFromMeasured : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, first, middle, final : SystemState name key value world error} ->
  (tape : Transitions initial final) -> (front : Transitions initial first) ->
  (left : Transition first middle) -> (suffix : Transitions middle final) ->
  appendTransitions front (MoreTransitions left suffix) = tape ->
  (position : Nat) -> transitionCount front = position ->
  {request : Action name key value world error} -> {tag : RuleTag} ->
  R239MeasuredSite request tag (S position) tape ->
  (head : R240SuffixHead suffix request ** transitionTag (suffixHead head) = tag)
r260HeadFromMeasured tape front left NoTransitions split position cut site =
  void (strictSelf (S position) (replace {p = LT (S position)}
    (trans (cong transitionCount (sym split)) (trans (transitionPrefixLength front left) (cong S cut)))
    (replace {p = \at => LT at (transitionCount tape)} (actualOrdinal site) (o19LocatedOrdinalBound (actualOccurrence site)))))
  where
    0 strictSelf : (n : Nat) -> LT n n -> Void
    strictSelf Z bound = uninhabited bound
    strictSelf (S n) (LTESucc bound) = strictSelf n bound
r260HeadFromMeasured tape front left (MoreTransitions {middle = next} edge rest) split position cut site =
  case r260SameMeasuredLabels tape
    (r240MeasureLabelled tape (appendTransitions front (MoreTransitions left NoTransitions)) edge rest
      (trans (appendTransitionsAssociative front (MoreTransitions left NoTransitions) (MoreTransitions edge rest)) split)
      Refl Refl (trans (transitionPrefixLength front left) (cong S cut))) site of
        (sameAction, sameTag) => (MkR240SuffixHead next edge rest Refl sameAction ** sameTag)
