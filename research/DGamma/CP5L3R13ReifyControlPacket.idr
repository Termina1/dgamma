module DGamma.CP5L3R13ReifyControlPacket

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R13ControlHeadWitness
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13PacketRow
import DGamma.CP5L3R13ReifyScannedControl
import DGamma.CP5L3R13ScannedControl
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Reflection from a proof-free roster row into the original packet type.
public export
0 l3r13ReifyControlPacket :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (tape : Transitions first end) ->
  {row : (Nat, Bool, RegistrationGeneration name)} ->
  Elem row (l3r13ControlRoster nameEq 0 [] tape) ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq tape ** l3r13PacketRow packet = row)
l3r13ReifyControlPacket {name} {key} {world} {error} {value} nameEq tape {row} member =
  unpack (l3r13ReifyScannedControl nameEq 0 [] tape member)
  where
    0 unpack : {picked : (Nat, Bool, RegistrationGeneration name)} ->
      L3R13ScannedControl name key world error value nameEq 0 [] tape picked ->
      (packet : LocatedGeneratedOrchestration name key world error value nameEq tape ** l3r13PacketRow packet = picked)
    unpack (L3R13ScannedAt _ cut site live scanned ordinal
      (L3R13ControlObserved actor removal fiber parent stamp found child current)) =
      (MkLocatedGeneratedOrchestration actor removal cut fiber parent found child site live scanned stamp current **
        cong (\physical => (physical, removal, stamp)) (sym ordinal))
