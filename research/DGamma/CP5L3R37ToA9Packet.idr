module DGamma.CP5L3R37ToA9Packet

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
0 l3r37ToA9Packet :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, finalState : SystemState name key value world error} -> {trace : Transitions initial finalState} ->
  (packet : L3R37StampedControl nameEq trace) ->
  (old : LocatedGeneratedOrchestration name key world error value nameEq trace **
    (generatedRemoval old = controlRemoval packet, generatedCurrent old = controlCurrent packet))
l3r37ToA9Packet (MkL3R37StampedControl actor False site cell parent found child ordinal live scan stamp current) =
  (MkLocatedGeneratedOrchestration actor False site cell parent found child ordinal live scan stamp current ** (Refl, Refl))
l3r37ToA9Packet (MkL3R37StampedControl actor True site cell parent found child ordinal live scan stamp current) =
  (MkLocatedGeneratedOrchestration actor True site cell parent found child ordinal live scan stamp current ** (Refl, Refl))
