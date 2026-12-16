module DGamma.CP5L3R12ExternalHeadFlag

import DGamma.Calculus
import DGamma.CP5L3R12RootControlFlag
import Decidable.Equality

%default total
%unbound_implicits off

||| Executable external-input observation on one action at its source cut.
||| The retired/removed actor is looked up only at that cut.
public export
l3r12ExternalHeadFlag : (nameEq : DecEq Nat) -> SystemState Nat Void (const Unit) Unit Void ->
  Action Nat Void (const Unit) Unit Void -> Bool
l3r12ExternalHeadFlag nameEq source (OInsert actor Root component) = True
l3r12ExternalHeadFlag nameEq source (ORetire actor) =
  l3r12RootControlFlag (map fiberParent (lookupFiber @{nameEq} actor (registry source)))
l3r12ExternalHeadFlag nameEq source (ORemove actor) =
  l3r12RootControlFlag (map fiberParent (lookupFiber @{nameEq} actor (registry source)))
l3r12ExternalHeadFlag nameEq source action = False
