module DGamma.L2R33ReachedEndpoint

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R27Native
import DGamma.L2R28InternalSchedules
import DGamma.L2R28InternalObservations
import DGamma.L2R30ReleaseBraid
import DGamma.L2R30RouteWords
import DGamma.L2R33EndpointRelation
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose R27 -> R28 False -> actual reached scheduler output. No total
||| SystemState equality is needed; the intermediate exact ordered snapshot
||| is projected to the same pointwise registry observation.
export
0 reachedExtensional : {0 final : SystemState Nat Bool (\k => Unit) Unit String} ->
  {0 run : Transitions (registeredState 0) final} ->
  (0 braid : ReleaseBraid {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) 1 (controlScheduleRun False) run) ->
  RegistryExtensional Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (registeredState 12) final
reachedExtensional braid = composeExtensionalEndpoints (controlScheduleEndpoint False)
  (braidExtensional (fst fixtureDictionaries) braid)
