module DGamma.L2R106StepWholeObservations

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape
import DGamma.L2R100ReachedWholeTape
import DGamma.L2R100RelocatedTape
import DGamma.L2R100ReplayedSuffix
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R105AdvanceInput
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105TrialSuccess

%default total
%unbound_implicits off

||| The suffix replay preserves the endpoint observation, not equality
||| of state records. The external alignment covers the whole splice.
export
0 stepWholeObservations : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} -> (observe : DecEq Nat) ->
  (request : DiscoveryInput initialName initialKey initial) ->
  (success : TrialSuccess ne ke (inputTape request) (inputSlot request)) ->
  (SameExternalOrchestration observe (inputTape request) (inputTape (advanceInput request success)),
    runtimeSnapshot (inputDestination request) = runtimeSnapshot (inputDestination (advanceInput request success)))
stepWholeObservations observe request (MkTrialSuccess _ _ _ run _) =
  (relocatedExternal run observe, suffixOrderedSnapshot (relocatedSuffix run))
