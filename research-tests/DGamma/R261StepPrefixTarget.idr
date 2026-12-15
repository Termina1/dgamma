module DGamma.R261StepPrefixTarget

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259StepAdvance
import DGamma.R260SameMeasuredLabels
import DGamma.R260StepCount
import DGamma.R261StepPrefixOrigin
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the returned tape at the fixed earlier slot. Its origin is the
||| same physical coordinate on the previous tape by the untouched-prefix
||| seal, so both labels of the previous occurrence transport forward.
public export
0 r261StepPrefixTarget : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (step : R259StepAdvance old) -> {request : Action name key value world error} -> {tag : RuleTag} -> {at : Nat} ->
  LT at position -> R239MeasuredSite request tag at (cursorTrace (rootCursor old)) ->
  R239MeasuredSite request tag at (cursorTrace (rootCursor (nextRoot step)))
r261StepPrefixTarget {name} {key} {world} {error} {value} old step {request} {tag} {at} earlier site =
  observe (o19SelectOrdinal (cursorTrace (rootCursor (nextRoot step))) at
    (replace {p = LT at} (sym (r260StepCount old step))
      (replace {p = \index => LT index (transitionCount (cursorTrace (rootCursor old)))}
        (actualOrdinal site) (o19LocatedOrdinalBound (actualOccurrence site)))))
  where
    0 observe : O19OccurrenceAt name key world error value (cursorTrace (rootCursor (nextRoot step))) at ->
      R239MeasuredSite request tag at (cursorTrace (rootCursor (nextRoot step)))
    observe hit = identify (MkR239MeasuredSite (atLocation hit) (atOrdinal hit) Refl)
      where
        0 identify : (native : R239MeasuredSite (atAction hit) (transitionTag (locatedTransition (atLocation hit))) at
          (cursorTrace (rootCursor (nextRoot step)))) ->
          R239MeasuredSite request tag at (cursorTrace (rootCursor (nextRoot step)))
        identify native = case r260SameMeasuredLabels (cursorTrace (rootCursor old))
            (r261StepPrefixOrigin old step earlier native) site of
          (action, rule) => replace {p = \label => R239MeasuredSite label tag at (cursorTrace (rootCursor (nextRoot step)))} action
            (replace {p = \nativeTag => R239MeasuredSite (atAction hit) nativeTag at (cursorTrace (rootCursor (nextRoot step)))} rule native)
