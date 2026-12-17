module DGamma.CP5L3R13ReadControlPacket

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R13ControlHeadWitness
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13PacketRow
import DGamma.CP5L3R13ReadScannedControl
import DGamma.CP5L3R13ScanOrdinal
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back any supplied packet, not only one produced by our reifier.
||| The scan fixes the ordinal; the real transition split fixes the tape.
public export
0 l3r13ReadControlPacket :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (tape : Transitions first end) ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq tape) ->
  Elem (l3r13PacketRow packet) (l3r13ControlRoster nameEq 0 [] tape)
l3r13ReadControlPacket {name} {key} {world} {error} {value} nameEq tape
  (MkLocatedGeneratedOrchestration actor removal located fiber parent found child site live scan stamp current) =
  replace {p = \trace => Elem (locatedActionOrdinal located, removal, stamp) (l3r13ControlRoster nameEq 0 [] trace)}
    (actionOccurrenceDecomposition located)
    (replace {p = \n => Elem (n, removal, stamp) (l3r13ControlRoster nameEq 0 [] (appendTransitions
      (beforeActionOccurrence located) (MoreTransitions (locatedTransition located) (afterActionOccurrence located))))}
      (l3r13ScanOrdinal scan)
      (l3r13ReadScannedControl (locatedTransition located) (afterActionOccurrence located) scan
        (replace {p = \native => L3R13ControlHeadWitness nameEq site live (actionBeforeState located) native (site, removal, stamp)}
          (sym (locatedAction located)) (L3R13ControlObserved actor removal fiber parent stamp found child current))))
