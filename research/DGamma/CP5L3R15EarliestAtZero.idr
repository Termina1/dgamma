module DGamma.CP5L3R15EarliestAtZero

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15TerminalAvailability
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Seal earliest availability from a terminal-cutter certificate. At
||| physical zero there is no smaller candidate, independently of the trail.
public export
0 l3r15EarliestAtZero : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {root : name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) trace) ->
  locatedActionOrdinal birth = 0 ->
  rootDeclaredProvisionsFree name key world error value keyEq component (actionBeforeState birth) = True ->
  EarliestAvailableRootBirth name key world error value nameEq keyEq trace root component birth
l3r15EarliestAtZero nameEq keyEq {component} birth zero available =
  case l3r15TerminalAvailability nameEq keyEq component (beforeActionOccurrence birth) available of
    (trail ** compatible) => MkEarliestAvailableRootBirth trail compatible
      (\earlier, less => void (belowZero earlier (replace {p = LT earlier} zero less)))
  where
    0 belowZero : (earlier : Nat) -> LT earlier 0 -> Void
    belowZero _ (LTESucc _) impossible
