module DGamma.CP5L3R43FromLegacyRetire

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R40RetireAtStamp
import DGamma.CP5L3R43RetireAtStamp
import Decidable.Equality

%default total
%unbound_implicits off

||| Forget the kind tag only after observing that it is the Retire tag.
public export
0 l3r43FromLegacyRetire :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, finalState : SystemState name key value world error} -> {tape : Transitions initial finalState} ->
  {stamp : RegistrationGeneration name} ->
  L3R40RetireAtStamp nameEq tape stamp -> L3R43RetireAtStamp nameEq tape stamp
l3r43FromLegacyRetire (MkLocatedGeneratedOrchestration actor False site cell parent found child ordinal live scan current exact ** (_, same)) =
  MkL3R43RetireAtStamp actor site cell parent found child ordinal live scan (trans exact (cong Just same))
l3r43FromLegacyRetire (MkLocatedGeneratedOrchestration _ True _ _ _ _ _ _ _ _ _ _ ** (Refl, _)) impossible
