module DGamma.CP5L3R67UnstampRetire

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37ControlAction
import DGamma.CP5L3R37StampedControl
import DGamma.CP5L3R43RetireAtStamp
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect the selected control's tag before reading its literal Retire.
public export
0 l3r67UnstampRetire :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, finalState : SystemState name key value world error} ->
  {tape : Transitions initial finalState} -> {stamp : RegistrationGeneration name} ->
  (control : L3R37StampedControl nameEq tape) ->
  controlRemoval control = False -> controlCurrent control = stamp ->
  L3R43RetireAtStamp nameEq tape stamp
l3r67UnstampRetire (MkL3R37StampedControl actor False site cell parent found owned ordinal live scan current exact) _ same =
  MkL3R43RetireAtStamp actor site cell parent found owned ordinal live scan (trans exact (cong Just same))
l3r67UnstampRetire (MkL3R37StampedControl _ True _ _ _ _ _ _ _ _ _ _) Refl _ impossible
