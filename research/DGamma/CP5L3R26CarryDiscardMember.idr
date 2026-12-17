module DGamma.CP5L3R26CarryDiscardMember

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R25OrdinaryDiscardFrame
import DGamma.CP5L3R25RetainedDiscardFrame
import DGamma.CP5O20GlobalActivationHistorySpike
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| A recorded discard survives on the very same unilateral scanner,
||| including across a later insertion or removal of the raw name.
public export
0 l3r26CarryDiscardMember :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, finalState : SystemState name key value world error} ->
  {tape : Transitions first finalState} ->
  {site : Nat} -> {index, finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq site index tape finalIndex events ->
  (stamp : RegistrationGeneration name) ->
  Elem stamp (indexedDeletedGenerations index) -> Elem stamp (indexedDeletedGenerations finalIndex)
l3r26CarryDiscardMember O20ActivationScanEnd stamp member = member
l3r26CarryDiscardMember {nameEq} {site} {index}
  (O20ActivationScanOrdinary op _ _ _ _ later) stamp member =
    l3r26CarryDiscardMember later stamp
      (replace {p = Elem stamp} (sym (l3r25OrdinaryDiscardFrame nameEq site index op)) member)
l3r26CarryDiscardMember {index = MkRegistrationIndexState _ _ _ _}
  (O20ActivationScanDeleted _ _ _ _ later) stamp member =
    l3r26CarryDiscardMember later stamp (There member)
l3r26CarryDiscardMember {nameEq} {site} {index}
  (O20ActivationScanRetained {child} {parent} {component} _ _ _ _ later) stamp member =
    l3r26CarryDiscardMember later stamp
      (replace {p = Elem stamp} (sym (l3r25RetainedDiscardFrame nameEq site index child parent component)) member)
