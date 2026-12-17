module DGamma.R248ToyRootAt

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R220BATrajectory
import DGamma.R240SealedHead
import DGamma.R247LocatedRootPhase
import DGamma.R248ToyAtReadback
import Data.Fin
import Decidable.Equality

%default total
%unbound_implicits off

||| At its own physical location a forced root birth is natively eligible.
||| Its shared-key forcing reason is separately read from the owner core.
public export
0 r248ToyRootAt :
  {initial, end : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  (tape : Transitions initial end) ->
  AlignedTransitions Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) tape ->
  (slot : Fin (transitionCount tape)) -> (root : Nat) -> (component : Component ToyKey ToyValue ToyRuntime String) ->
  r220ProjectedEdge tape slot = (OInsert root Root component, OInsertTag) ->
  (hit : LocatedActionOccurrence (OInsert root Root component) tape **
    (locatedActionOrdinal hit = finToNat slot,
     r240TagAt {name = Nat} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String} (finToNat slot) tape = Just OInsertTag,
     lookupFiber @{the (DecEq Nat) %search} {name = Nat} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String} root (registry (actionBeforeState hit)) = Nothing,
     provisionsDisjointFrom @{the (DecEq ToyKey) %search} {name = Nat} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String}
       (componentProvisions component) (bindings (registry (actionBeforeState hit))) = True))
r248ToyRootAt tape aligned slot root component exact =
  case r248ToyAtReadback tape slot (OInsert root Root component) OInsertTag exact of
    (hit ** (coordinate, _, scannerTag)) =>
      case r247LocatedRootPhase (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) root component aligned hit of
        (fresh, eligible, _) => (hit ** (coordinate, scannerTag, fresh, eligible))
