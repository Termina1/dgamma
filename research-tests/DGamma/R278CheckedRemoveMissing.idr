module DGamma.R278CheckedRemoveMissing

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O20PairedRemovalSpike
import DGamma.R247ControlPhase
import DGamma.R264ControlRow

%default total
%unbound_implicits off

||| A checked Remove makes the actual post-control lookup absent. This is
||| stronger than loss of activity and deliberately not asserted for Retire.
public export
0 r278CheckedRemoveMissing :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {keyEq : DecEq key} -> {parent : Parent name} -> {controlled : name} ->
  {before, afterState : SystemState name key value world error} -> {edge : Transition before afterState} ->
  R264ControlRow nameEq keyEq parent controlled LocalRemove edge ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled (registry afterState) = Nothing
r278CheckedRemoveMissing nameEq {controlled} row =
  case controlPhase row of
    R247RemovePhase tagged retiredFlag inactiveFlag childless same =>
      trans (cong (\state => lookupFiber @{nameEq} controlled (registry state)) same)
        (o20DeletedLookupAbsent nameEq controlled (registry before))
