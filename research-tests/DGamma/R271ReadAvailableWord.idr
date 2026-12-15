module DGamma.R271ReadAvailableWord

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R247LocatedRootPhase
import DGamma.R262NativeWord
import DGamma.R264LocatedHead
import DGamma.R271AvailableAt
import DGamma.R271AvailableWord

%default total
%unbound_implicits off

||| Invert the aligned native Insert at every reached birth. Independent
||| of whether a selected forcing Remove still lies in the owner core.
public export
0 r271ReadAvailableWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, final : SystemState name key value world error} -> {tape : Transitions first final} ->
  {word : List (Action name key value world error, RuleTag)} ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  (native : R262NativeWord tape word) -> R271AvailableWord nameEq keyEq native
r271ReadAvailableWord nameEq keyEq _ R262NativeEnd = ()
r271ReadAvailableWord nameEq keyEq aligned (R262NativeStep {first} {request} edge rest action _ later) =
  case aligned of
    AlignedStep _ _ _ _ tail => (readAt request action, r271ReadAvailableWord nameEq keyEq tail later)
  where
    0 readAt : (actual : Action name key value world error) -> transitionAction edge = actual ->
      R271AvailableAt nameEq keyEq first actual
    readAt (OInsert root Root component) exact =
      case r247LocatedRootPhase nameEq keyEq root component aligned (r264LocatedHead edge rest exact) of
        (fresh, free, _) => (fresh, free)
    readAt (OInsert _ (ChildOf _) _) _ = ()
    readAt (ORetire _) _ = ()
    readAt (ORemove _) _ = ()
    readAt (LBegin _) _ = ()
    readAt (LAdvance _) _ = ()
    readAt (LDivert _) _ = ()
    readAt (LLeave _) _ = ()
    readAt (LUnload _) _ = ()
