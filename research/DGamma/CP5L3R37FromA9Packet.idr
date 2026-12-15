module DGamma.CP5L3R37FromA9Packet

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R37ControlAction
import DGamma.CP5L3R37StampedControl
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 l3r37FromA9Packet :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, finalState : SystemState name key value world error} -> {trace : Transitions initial finalState} ->
  (old : LocatedGeneratedOrchestration name key world error value nameEq trace) ->
  (packet : L3R37StampedControl nameEq trace **
    (controlRemoval packet = generatedRemoval old, controlCurrent packet = generatedCurrent old))
l3r37FromA9Packet (MkLocatedGeneratedOrchestration actor False site cell parent found child ordinal live scan stamp current) =
  (MkL3R37StampedControl actor False site cell parent found child ordinal live scan stamp current ** (Refl, Refl))
l3r37FromA9Packet (MkLocatedGeneratedOrchestration actor True site cell parent found child ordinal live scan stamp current) =
  (MkL3R37StampedControl actor True site cell parent found child ordinal live scan stamp current ** (Refl, Refl))
