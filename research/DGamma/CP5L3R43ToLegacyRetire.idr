module DGamma.CP5L3R43ToLegacyRetire

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R40RetireAtStamp
import DGamma.CP5L3R43RetireAtStamp
import Decidable.Equality

%default total
%unbound_implicits off

||| Rebuild precisely the old Retire branch with the same occurrence.
public export
0 l3r43ToLegacyRetire :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, finalState : SystemState name key value world error} -> {tape : Transitions initial finalState} ->
  {stamp : RegistrationGeneration name} ->
  L3R43RetireAtStamp nameEq tape stamp -> L3R40RetireAtStamp nameEq tape stamp
l3r43ToLegacyRetire {stamp} (MkL3R43RetireAtStamp actor site cell parent found child ordinal live scan exact) =
  (MkLocatedGeneratedOrchestration actor False site cell parent found child ordinal live scan stamp exact ** (Refl, Refl))
