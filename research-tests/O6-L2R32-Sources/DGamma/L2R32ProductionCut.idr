module DGamma.L2R32ProductionCut

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Build the production (not the namesake research) tape from a native prefix.
public export
0 productionTape : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} ->
  (run : Transitions first final) -> DGamma.CP3.AvailabilityTrace name key world error value run
productionTape {first} NoTransitions = DGamma.CP3.AvailabilityEnd first
productionTape {first} (MoreTransitions step rest) = DGamma.CP3.AvailabilityStep first step rest (productionTape rest)

||| The current cut checks the endpoint of the actual before tape.
export
0 productionCutAtEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  {first, final : SystemState name key value world error} -> (run : Transitions first final) ->
  DGamma.CP3.rootCutCompatible name key world error value ne ke comp
    (transitionCount run) (productionTape run) =
  DGamma.CP3.rootDeclaredProvisionsFree name key world error value ke comp final
productionCutAtEnd ne ke comp NoTransitions = Refl
productionCutAtEnd ne ke comp (MoreTransitions step rest) = productionCutAtEnd ne ke comp rest
