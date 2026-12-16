module DGamma.L2R98CompareActualLateRoot

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R76RootInsertSnapshot
import DGamma.L2R86RootOverlay
import DGamma.L2R98RootOnlyFrame

%default total
%unbound_implicits off

||| Compare the ordered endpoint to the actual original late Root result.
||| The original late check supplies its literal prepend; no Root is
||| re-evaluated, and no registry proof or dictionary is equated.
export
0 compareActualLateRoot : {0 old, late : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (root : Nat) -> (moving : Component Bool (\_ => Unit) Unit String) ->
  (edge : Transition old late) -> (0 label : transitionAction edge = OInsert root Root moving) ->
  (reached : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 frame : RootOnlyFrame root moving old reached) ->
  runtimeSnapshot reached = runtimeSnapshot late
compareActualLateRoot {old} {late} root moving (Fired ne ke _ tag actual) label reached frame =
  trans (reachedWithRoot frame) (trans (sym (cong (rootOverlay root moving) (originalWithoutChild frame)))
    (sym (rootInsertSnapshot ne ke root moving old late tag aligned)))
  where
    0 aligned : checkedApplyAction @{ne} @{ke} (OInsert root Root moving) old = Just (tag, late)
    aligned = replace {p = \op => checkedApplyAction @{ne} @{ke} op old = Just (tag, late)} label actual
