module DGamma.R287ReadExpectedControl

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R281ReadReachedControl

%default total
%unbound_implicits off

||| The actual reached row reader accepts when the fixed controlled row
||| has the authentic expected parent. A mismatching result would name
||| a second lookup at the same name and cut.
public export
0 r287ReadExpectedControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, final : SystemState name key value world error} -> {tape : Transitions first final} ->
  (aligned : AlignedTransitions name key world error value nameEq keyEq tape) ->
  (controlled : name) -> (expected : Parent name) ->
  {request : Action name key value world error} -> (control : O19LocalControl controlled request) ->
  (hit : LocatedActionOccurrence request tape) -> (fiber : Fiber name key value world error) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled (registry (actionBeforeState hit)) = Just fiber ->
  fiberParent fiber = expected ->
  (accepted : R264ControlRow nameEq keyEq expected controlled control (locatedTransition hit) **
    r281ReadReachedControl nameEq keyEq aligned controlled expected control hit = Right accepted)
r287ReadExpectedControl {name} {key} {world} {error} {value}
    nameEq keyEq aligned controlled expected control hit fiber found correct =
  observe (r281ReadReachedControl nameEq keyEq aligned controlled expected control hit) Refl
  where
    0 observe : (seen : Either (actual : Fiber name key value world error **
        (lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled (registry (actionBeforeState hit)) = Just actual,
         Not (fiberParent actual = expected)))
        (R264ControlRow nameEq keyEq expected controlled control (locatedTransition hit))) ->
      (0 exact : r281ReadReachedControl nameEq keyEq aligned controlled expected control hit = seen) ->
      (accepted : R264ControlRow nameEq keyEq expected controlled control (locatedTransition hit) **
        r281ReadReachedControl nameEq keyEq aligned controlled expected control hit = Right accepted)
    observe (Left (_ ** (actualFound, other))) _ =
      void (other (trans (cong fiberParent (justInjective (trans (sym actualFound) found))) correct))
    observe (Right accepted) exact = (accepted ** exact)
