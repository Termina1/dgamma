module DGamma.CP5L3R12ScanExternalInputs

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R12DecExternalInput
import DGamma.CP5L3R12ExternalInputWord
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce an exact external projection of one native tape, including
||| evidence for every omitted edge and each accepted root birth/control.
public export
0 l3r12ScanExternalInputs : {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  (nameEq : DecEq Nat) -> (ordinal : Nat) -> (tape : Transitions first end) ->
  (events : List (Nat, Action Nat Void (const Unit) Unit Void) ** L3R12ExternalInputWord nameEq ordinal tape events)
l3r12ScanExternalInputs nameEq ordinal NoTransitions = ([] ** L3R12ExternalEnd)
l3r12ScanExternalInputs nameEq ordinal (MoreTransitions edge tail) =
  case l3r12ScanExternalInputs nameEq (S ordinal) tail of
    (events ** classified) => case l3r12DecExternalInput nameEq edge of
      No internal => (events ** L3R12ExternalSkip edge tail internal classified)
      Yes external => ((ordinal, transitionAction edge) :: events **
        L3R12ExternalKeep (transitionAction edge) edge tail external Refl classified)
