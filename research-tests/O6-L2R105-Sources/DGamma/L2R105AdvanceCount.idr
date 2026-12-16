module DGamma.L2R105AdvanceCount

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape
import DGamma.L2R100ReachedWholeTape
import DGamma.L2R100RelocatedTape
import DGamma.L2R100RelocatedWholeCount
import DGamma.L2R100ReplayedSuffix
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R105AdvanceInput
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105TrialSuccess

%default total
%unbound_implicits off

||| Whole physical count on the actual input constructed for recursion.
export
0 advanceCount : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (request : DiscoveryInput initialName initialKey initial) ->
  (success : TrialSuccess ne ke (inputTape request) (inputSlot request)) ->
  transitionCount (inputTape request) = transitionCount (inputTape (advanceInput request success))
advanceCount request (MkTrialSuccess hit five _ run _) =
  relocatedWholeCount (rootOccurrence hit) (observedCut five) run
