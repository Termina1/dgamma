module DGamma.L2R112NativeEndpointValid

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R95TransferRegistryAcceptance
import DGamma.L2R112NativeInput

%default total
%unbound_implicits off

||| Endpoint validity also covers the unchanged or empty input. Each
||| captured Fired decision pair proves its own target well formed, and
||| positive registry acceptance transfers to the fixed requested pair.
export
0 nativeEndpointValid : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 initialName : DecEq name} -> {0 initialKey : DecEq key} ->
  {initial : SystemState name key value world error} -> (input : NativeInput initialName initialKey initial) ->
  registryWellFormed @{ne} @{ke} (destination input) = True
nativeEndpointValid ne ke {initialName} {initialKey} {initial} input =
  along (availability input) (transferRegistryAcceptance initialName ne initialKey ke initial (initialValid input))
  where
    0 along : {0 a, z : SystemState name key value world error} -> {0 run : Transitions a z} ->
      (trail : DGamma.CP3.AvailabilityTrace name key world error value run) ->
      (0 accepted : registryWellFormed @{ne} @{ke} a = True) -> registryWellFormed @{ne} @{ke} z = True
    along (DGamma.CP3.AvailabilityEnd _) accepted = accepted
    along (DGamma.CP3.AvailabilityStep {middle} here (Fired cn ck action tag checked) _ later) _ =
      along later (transferRegistryAcceptance cn ne ck ke middle (checkedActionTargetValid cn ck action here middle tag checked))
