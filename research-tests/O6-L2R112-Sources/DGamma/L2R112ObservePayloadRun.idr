module DGamma.L2R112ObservePayloadRun

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R10PhaseScan
import DGamma.L2R72PhysicalCut
import DGamma.L2R72ResearchTrail
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R106ComposeExternal
import DGamma.L2R106ReflexiveExternal
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109WholeRelocation
import DGamma.L2R110CertifiedWholeRelocation
import DGamma.L2R110RankedWholeScans
import DGamma.L2R111CertifiedPayloadWhole
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112NativeInput
import DGamma.L2R112AdvanceNative
import DGamma.L2R112AdvanceNativeCount
import DGamma.L2R112PayloadRun
import DGamma.L2R112SlotFreeRun
import DGamma.L2R112PayloadObservations

%default total
%unbound_implicits off

||| Compose exactly the R109 observations and R110 phase certificates
||| along the stored itinerary, without replay or comparison of states.
export
0 observePayloadRun : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {initial : SystemState name key value world error} -> {0 source, terminal : NativeInput initialName initialKey initial} ->
  {0 successes : Nat} -> SlotFreeRun ne ke owner child source terminal successes ->
  PayloadObservations ne ke source terminal successes
observePayloadRun {ne} {ke} run = readRun run
  where
    0 stationary : {0 here : NativeInput initialName initialKey initial} -> PayloadObservations ne ke here here Z
    stationary = PayloadObserved Refl (\dec => reflexiveExternal dec (tape here)) Refl Refl (\positive => absurd positive)

    0 step : {0 here, final : NativeInput initialName initialKey initial} -> {0 j, steps : Nat} ->
      (hit : RootBirthAt (tape here) (j + 5)) -> (five : FiveBeforeBirth hit) ->
      (moved : RequestedPayloadSuccess ne ke initialName initialKey owner child hit five (availability here)) ->
      PayloadObservations ne ke (advanceNative here moved) final steps -> PayloadObservations ne ke here final (S steps)
    step {here} hit five moved@(ReachedRequestedPayload
        (ReachedCertifiedPayloadWhole (ReachedCertifiedWhole whole _ _ _ scanner _ read accepted) _ _) _ _ _ _) later =
      PayloadObserved
        (trans (wholeSnapshot whole) (orderedEndpoint later))
        (\observe => composeExternal (wholeSameExternal whole observe) (externalOrder later observe))
        (trans (advanceNativeCount here hit five moved) (physicalCount later))
        (trans (sourcePhase scanner) (trans (sym (trans read accepted)) (phaseAgreement later)))
        (\_ => trans (sym (phaseAgreement later)) (trans read accepted))

    0 walk : {0 here, final : NativeInput initialName initialKey initial} -> {0 j, endChild, steps : Nat} ->
      PayloadRun ne ke owner child here j final endChild steps -> PayloadObservations ne ke here final steps
    walk (PayloadStopped _ _ _ _) = stationary
    walk (PayloadAdvanced _ hit five moved _ rest) = step hit five moved (walk rest)

    0 readRun : {0 start, end : NativeInput initialName initialKey initial} -> {0 moves : Nat} ->
      SlotFreeRun ne ke owner child start end moves -> PayloadObservations ne ke start end moves
    readRun (NoRawChild _) = stationary
    readRun (FromRawChild _ _ itinerary _) = walk itinerary
