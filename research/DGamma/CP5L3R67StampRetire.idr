module DGamma.CP5L3R67StampRetire

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37ControlAction
import DGamma.CP5L3R37StampedControl
import DGamma.CP5L3R43RetireAtStamp
import Decidable.Equality

%default total
%unbound_implicits off

||| Present one portable Retire to the selector as the same original control.
public export
0 l3r67StampRetire :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, finalState : SystemState name key value world error} ->
  {tape : Transitions initial finalState} -> {stamp : RegistrationGeneration name} ->
  L3R43RetireAtStamp nameEq tape stamp ->
  (control : L3R37StampedControl nameEq tape **
    (controlRemoval control = False, controlCurrent control = stamp))
l3r67StampRetire {stamp} (MkL3R43RetireAtStamp actor site cell parent found owned ordinal live scan exact) =
  (MkL3R37StampedControl actor False site cell parent found owned ordinal live scan stamp exact ** (Refl, Refl))
