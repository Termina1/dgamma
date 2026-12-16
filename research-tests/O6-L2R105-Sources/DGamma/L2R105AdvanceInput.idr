module DGamma.L2R105AdvanceInput

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape
import DGamma.L2R100ReachedWholeTape
import DGamma.L2R100RelocatedTape
import DGamma.L2R100ReplayedSuffix
import DGamma.L2R101CursorControls
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R104ReachedAvailability
import DGamma.L2R104RelocatedUnique
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105TrialSuccess

%default total
%unbound_implicits off

||| Reuse R104 trail reconstruction and uniqueness transport, without
||| calling its discovery wrapper. This does not evaluate another trial.
||| The next run will receive the actual tape at the next physical slot.
public export
advanceInput : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (request : DiscoveryInput initialName initialKey initial) ->
  TrialSuccess ne ke (inputTape request) (inputSlot request) -> DiscoveryInput initialName initialKey initial
advanceInput request (MkTrialSuccess hit five _ run evidence) =
  MkDiscoveryInput (suffixDestination (relocatedSuffix run)) (reachedWholeTape (observedCut five) run)
    (reachedAvailability (observedCut five) run (preBirthTrail hit)) (S (inputSlot request))
    (inputValid request)
    (relocatedUnique (rootOccurrence hit) (observedCut five) run (fst (fst (snd evidence))) (inputUnique request))
