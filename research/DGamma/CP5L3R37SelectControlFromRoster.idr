module DGamma.CP5L3R37SelectControlFromRoster

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13PacketRow
import DGamma.CP5L3R13ReadControlPacket
import DGamma.CP5L3R13ReifyControlPacket
import DGamma.CP5L3R37FromA9Packet
import DGamma.CP5L3R37StampedControl
import DGamma.CP5L3R37ToA9Packet
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift an ordinal-forgetting selection on the exact native rosters to
||| actual packets. The reifier checks the target occurrence at its OWN site.
public export
0 l3r37SelectControlFromRoster :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (mapStamp : RegistrationGeneration name -> RegistrationGeneration name) ->
  ((row : (Nat, Bool, RegistrationGeneration name)) -> Elem row (l3r13ControlRoster nameEq Z [] tapeL) ->
    (site : Nat ** Elem (site, fst (snd row), mapStamp (snd (snd row))) (l3r13ControlRoster nameEq Z [] tapeR))) ->
  (source : L3R37StampedControl nameEq tapeL) ->
  (target : L3R37StampedControl nameEq tapeR **
    (controlRemoval target = controlRemoval source, mapStamp (controlCurrent source) = controlCurrent target))
l3r37SelectControlFromRoster {nameEq} {tapeL} {tapeR} mapStamp select source =
  case l3r37ToA9Packet source of
    (native ** (sourceKind, sourceStamp)) =>
      case select (l3r13PacketRow native) (l3r13ReadControlPacket nameEq tapeL native) of
        (_ ** selected) => case l3r13ReifyControlPacket nameEq tapeR selected of
          (peer ** readback) => case l3r37FromA9Packet peer of
            (reduced ** (targetKind, targetStamp)) => (reduced **
              (trans targetKind (trans (cong (fst . snd) readback) sourceKind),
               trans (cong mapStamp (sym sourceStamp)) (trans (sym (cong (snd . snd) readback)) (sym targetStamp))))
