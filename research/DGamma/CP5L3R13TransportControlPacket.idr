module DGamma.CP5L3R13TransportControlPacket

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13ControlRowTransport
import DGamma.CP5L3R13PacketRow
import DGamma.CP5L3R13ReadControlPacket
import DGamma.CP5L3R13ReifyControlPacket
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 l3r13TransportControlPacket :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (stampMap : RegistrationGeneration name -> RegistrationGeneration name) ->
  L3R13ControlRowTransport stampMap (l3r13ControlRoster nameEq 0 [] left) (l3r13ControlRoster nameEq 0 [] right) ->
  (source : LocatedGeneratedOrchestration name key world error value nameEq left) ->
  (target : LocatedGeneratedOrchestration name key world error value nameEq right **
    l3r13PacketRow target = (locatedActionOrdinal (generatedOccurrence source), generatedRemoval source,
      stampMap (generatedCurrent source)))
l3r13TransportControlPacket nameEq left right stampMap transfer source =
  l3r13ReifyControlPacket nameEq right (transfer (l3r13PacketRow source) (l3r13ReadControlPacket nameEq left source))
