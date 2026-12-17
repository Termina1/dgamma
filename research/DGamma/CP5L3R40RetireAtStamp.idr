module DGamma.CP5L3R40RetireAtStamp

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import Decidable.Equality

%default total
%unbound_implicits off

||| Existence on this literal tape of a generated O-Retire whose current
||| actor generation is this exact stamp. The occurrence type is shared
||| with A9, but this demand has no word, occurrence map, or Remove case.
public export
0 L3R40RetireAtStamp :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finish : SystemState name key value world error} ->
  (nameEq : DecEq name) -> Transitions initial finish -> RegistrationGeneration name -> Type
L3R40RetireAtStamp {name} {key} {world} {error} {value} nameEq tape stamp =
  (packet : LocatedGeneratedOrchestration name key world error value nameEq tape **
    (generatedRemoval packet = False, generatedCurrent packet = stamp))
