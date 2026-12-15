module DGamma.R260StepTailTarget

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259StepAdvance
import DGamma.R259StepTailOrigin
import DGamma.R260SameMeasuredLabels
import DGamma.R260StepCount
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the real returned tape at the same suffix coordinate. The seal
||| identifies its source ordinal; matching source labels there proves both
||| the action and tag. Nothing is replayed from the initial Begin.
public export
0 r260StepTailTarget : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (step : R259StepAdvance old) -> {request : Action name key value world error} -> {tag : RuleTag} -> {at : Nat} ->
  LTE (S (S position)) at -> R239MeasuredSite request tag at (cursorTrace (rootCursor old)) ->
  R239MeasuredSite request tag at (cursorTrace (rootCursor (nextRoot step)))
r260StepTailTarget {name} {key} {world} {error} {value} old step {request} {tag} {at} past site =
  read (o19SelectOrdinal (cursorTrace (rootCursor (nextRoot step))) at
    (replace {p = LT at} (sym (r260StepCount old step))
      (replace {p = \index => LT index (transitionCount (cursorTrace (rootCursor old)))}
        (actualOrdinal site) (o19LocatedOrdinalBound (actualOccurrence site)))))
  where
    0 read : O19OccurrenceAt name key world error value (cursorTrace (rootCursor (nextRoot step))) at ->
      R239MeasuredSite request tag at (cursorTrace (rootCursor (nextRoot step)))
    read observed = choose (MkR239MeasuredSite (atLocation observed) (atOrdinal observed) Refl)
      where
        0 choose : (hit : R239MeasuredSite (atAction observed) (transitionTag (locatedTransition (atLocation observed))) at
          (cursorTrace (rootCursor (nextRoot step)))) -> R239MeasuredSite request tag at (cursorTrace (rootCursor (nextRoot step)))
        choose hit = case r260SameMeasuredLabels (cursorTrace (rootCursor old)) (r259StepTailOrigin old step past hit) site of
          (action, rule) => replace {p = \label => R239MeasuredSite label tag at (cursorTrace (rootCursor (nextRoot step)))} action
            (replace {p = \nativeTag => R239MeasuredSite (atAction observed) nativeTag at (cursorTrace (rootCursor (nextRoot step)))} rule hit)
