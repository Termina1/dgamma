module DGamma.L2R106ReachedChecks

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R10PhaseScan
import DGamma.L2R26WordBirth
import DGamma.L2R106UnslottedInput

%default total
%unbound_implicits off

||| No-step runs may be refused because the original scan rejected them;
||| they preserve supplied positivity, not manufacture it. A positive
||| run has both checked facts from its actual last relocation.
public export
0 ReachedChecks : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  UnslottedInput initialName initialKey initial -> UnslottedInput initialName initialKey initial -> Nat -> Type
ReachedChecks ne ke source reached 0 =
  ((checkName : DecEq Nat) -> (checkKey : DecEq Bool) ->
    (0 oldValid : registryWellFormed @{checkName} @{checkKey} (tapeDestination source) = True) ->
    registryWellFormed @{checkName} @{checkKey} (tapeDestination reached) = True,
    (0 oldPhase : phaseScanOk ne ke (nativeTrailOfChain (checkedTape source)) = True) ->
    phaseScanOk ne ke (nativeTrailOfChain (checkedTape reached)) = True)
ReachedChecks ne ke source reached (S previous) =
  ((checkName : DecEq Nat) -> (checkKey : DecEq Bool) ->
    registryWellFormed @{checkName} @{checkKey} (tapeDestination reached) = True,
    phaseScanOk ne ke (nativeTrailOfChain (checkedTape reached)) = True)
