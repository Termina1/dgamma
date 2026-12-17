module DGamma.R259StepHeadSite

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R239PhysicalTail
import DGamma.R240ActualOutcome
import DGamma.R258RootCursor
import DGamma.R259StepAdvance
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r259StepHeadSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (step : R259StepAdvance old) -> R239MeasuredSite (transitionAction (headEdge step)) (transitionTag (headEdge step))
    (S position) (cursorTrace (rootCursor old))
r259StepHeadSite old step = r240MeasureLabelled (cursorTrace (rootCursor old))
  (appendTransitions (beforeActionOccurrence (actualOccurrence (rootSite old)))
    (MoreTransitions (locatedTransition (actualOccurrence (rootSite old))) NoTransitions))
  (headEdge step) (headRest step)
  (trans (appendTransitionsAssociative (beforeActionOccurrence (actualOccurrence (rootSite old)))
    (MoreTransitions (locatedTransition (actualOccurrence (rootSite old))) NoTransitions)
    (MoreTransitions (headEdge step) (headRest step)))
    (trans (cong (\tail => appendTransitions (beforeActionOccurrence (actualOccurrence (rootSite old)))
      (MoreTransitions (locatedTransition (actualOccurrence (rootSite old))) tail)) (headExact step))
      (actionOccurrenceDecomposition (actualOccurrence (rootSite old))))) Refl Refl
  (trans (transitionPrefixLength (beforeActionOccurrence (actualOccurrence (rootSite old)))
    (locatedTransition (actualOccurrence (rootSite old)))) (cong S (actualOrdinal (rootSite old))))
