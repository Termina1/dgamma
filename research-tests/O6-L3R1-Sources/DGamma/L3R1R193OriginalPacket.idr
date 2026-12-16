module DGamma.L3R1R193OriginalPacket

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP5L3R1CurrentWithdrawal
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R178GeneratedOrchestrationFixtures
import DGamma.R192RemovedBirthCurrentNameProbe
import DGamma.R193VestigialHistoryTransportPositive
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exercise the new one-sided producer on the R193 original tapes, not on
||| a fabricated canonical package. Its actual present child1 and mapped
||| missing name2 give a full packet for the scanner's birth at ordinal 2.
export
0 l3r1R193OriginalPacket :
  (packet : VestigialEndpointGeneration Nat R45Key Unit String R45Value r45NameEq r45KeyEq
    (leftFinalGenerations (generatedRegistrationTree r193HistoricalSameInputs))
    (leftDeletedGenerations (generatedRegistrationTree r193HistoricalSameInputs))
    1 r193HistoricalClosed ** vestigialGeneration packet = MkRegistrationGeneration 1 2)
l3r1R193OriginalPacket = observe
  (l3r1PresentLeftAtMissingRight Nat R45Key Unit String R45Value r45NameEq r45KeyEq
    r193HistoricalClosedTrace r193HistoricalClosedTrace r193HistoricalSameInputs
    aligned aligned Refl 1 r45ChildRetired
    (fst r193VestigialCurrentPresence) (snd r193VestigialCurrentPresence))
  where
    0 aligned : AlignedTransitions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r193HistoricalClosedTrace
    aligned =
      AlignedStep (OInsert 0 Root r45Parent) OInsertTag r45ParentInsertChecked _
        (AlignedStep (LBegin 0) LBeginTag r45BeginChecked _
          (AlignedStep (OInsert 1 (ChildOf 0) r45Child) OInsertTag r45ChildInsertChecked _
            (AlignedStep (LAdvance 0) LFinishTag
              (checkedFromRaw r45NameEq r45KeyEq (LAdvance 0) r45SourcePairFinal r178ParentDoneState
                LFinishTag (checkedTransitionTargetValid r45ChildInsert) Refl) _
              (AlignedStep (ORetire 1) ORetireTag
                (checkedFromRaw r45NameEq r45KeyEq (ORetire 1) r178ParentDoneState r178RightFinal
                  ORetireTag (checkedTransitionTargetValid r178ParentFinish) Refl) _
                (AlignedStep (ORetire 0) ORetireTag
                  (checkedFromRaw r45NameEq r45KeyEq (ORetire 0) r178RightFinal r193HistoricalParentRetired
                    ORetireTag (checkedTransitionTargetValid r178ChildRetire) Refl) _
                  (AlignedStep (LLeave 0) LLeaveTag
                    (checkedFromRaw r45NameEq r45KeyEq (LLeave 0) r193HistoricalParentRetired r193HistoricalLeaving
                      LLeaveTag (checkedTransitionTargetValid r193HistoricalRetire) Refl) _
                    (AlignedStep (LUnload 0) LUnloadTag
                      (checkedFromRaw r45NameEq r45KeyEq (LUnload 0) r193HistoricalLeaving r193HistoricalClosed
                        LUnloadTag (checkedTransitionTargetValid r193HistoricalLeave) Refl)
                      NoTransitions AlignedEnd)))))))

    0 observe :
      (packet : VestigialEndpointGeneration Nat R45Key Unit String R45Value r45NameEq r45KeyEq
        (leftFinalGenerations (generatedRegistrationTree r193HistoricalSameInputs))
        (leftDeletedGenerations (generatedRegistrationTree r193HistoricalSameInputs))
        1 r193HistoricalClosed) ->
      (observed : VestigialEndpointGeneration Nat R45Key Unit String R45Value r45NameEq r45KeyEq
        (leftFinalGenerations (generatedRegistrationTree r193HistoricalSameInputs))
        (leftDeletedGenerations (generatedRegistrationTree r193HistoricalSameInputs))
        1 r193HistoricalClosed ** vestigialGeneration observed = MkRegistrationGeneration 1 2)
    observe packet = (packet ** justInjective (trans (sym (vestigialGenerationCurrent packet)) Refl))
