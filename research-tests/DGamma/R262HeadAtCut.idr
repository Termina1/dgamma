module DGamma.R262HeadAtCut

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R260SameMeasuredLabels
import Data.Nat

%default total
%unbound_implicits off

||| Inspect the actual suffix at the current cut. A measured site at the
||| cut forbids an empty suffix and pins both labels of its first edge.
public export
0 r262HeadAtCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, cut, final : SystemState name key value world error} ->
  (tape : Transitions initial final) -> (front : Transitions initial cut) ->
  (suffix : Transitions cut final) -> appendTransitions front suffix = tape ->
  (position : Nat) -> transitionCount front = position ->
  {request : Action name key value world error} -> {tag : RuleTag} ->
  R239MeasuredSite request tag position tape ->
  (head : R240SuffixHead suffix request ** transitionTag (suffixHead head) = tag)
r262HeadAtCut tape front NoTransitions exact position count site =
  void (strictSelf position (replace {p = LT position}
    (trans (cong transitionCount (sym exact)) (trans (countEnd front) count))
    (replace {p = \at => LT at (transitionCount tape)} (actualOrdinal site)
      (o19LocatedOrdinalBound (actualOccurrence site)))))
  where
    0 strictSelf : (n : Nat) -> LT n n -> Void
    strictSelf Z bound = uninhabited bound
    strictSelf (S n) (LTESucc bound) = strictSelf n bound

    0 countEnd : {start, end : SystemState name key value world error} ->
      (earlier : Transitions start end) -> transitionCount (appendTransitions earlier NoTransitions) = transitionCount earlier
    countEnd NoTransitions = Refl
    countEnd (MoreTransitions _ rest) = cong S (countEnd rest)
r262HeadAtCut tape front (MoreTransitions {middle = next} edge rest) exact position count site =
  case r260SameMeasuredLabels tape (r239MeasureSite front edge rest tape exact position count) site of
    (action, rule) => (MkR240SuffixHead next edge rest Refl action ** rule)
