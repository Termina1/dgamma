module DGamma.L2R69WholeChildSevenFresh

import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R32PhysicalCuts
import DGamma.L2R34Native
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R53NativePublisher
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R54PublicationTape
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R65ArrivalTape
import DGamma.L2R65AttachedBodyTape
import DGamma.L2R65ChildBirth
import DGamma.L2R65ChildRelease
import DGamma.L2R65ChildReleaseLead
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65RootEightTape
import DGamma.L2R66PositiveAttachment
import DGamma.L2R66ReturnedArrivalPrefix
import DGamma.L2R66WholeAttachmentTape
import DGamma.L2R66WholeBlockSplit
import DGamma.L2R66WholeEightPrefix
import DGamma.L2R67BeforeChildSeven
import DGamma.L2R67OpenedSixPrefix
import DGamma.L2R69WholeChildSevenBirth
import DGamma.Metatheory
import Data.DPair
import Data.Fin
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Freshness comes from the actual checked Child7 insertion in the
||| opened owner6 state. It is not a later registry absence.
export
0 wholeChildSevenFresh : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} 7 (registry (registrationBefore (wholeChildSevenBirth returned life positive))) = Nothing
wholeChildSevenFresh returned life positive = readFresh
  (earlyApplicationFinal (opening episode)) (childBorn (birth episode)) (childInserted (birth episode))
  where
    0 episode : ReleasedEpisode (pubEnd life) (pubCell life)
    episode = releasedEpisode positive

    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    0 readFresh : (before, after : St) ->
      (0 check : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
        (OInsert 7 (ChildOf 6) (anchorComponent True)) before = Just (OInsertTag, after)) ->
      lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
        @{fst fixtureDictionaries} 7 (registry before) = Nothing
    readFresh (MkSystemState ambient cells) after check =
      case foreignInsertPlanView (fst fixtureDictionaries) (snd fixtureDictionaries)
        7 (ChildOf 6) (anchorComponent True) ambient cells OInsertTag after
        (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 7 (ChildOf 6) (anchorComponent True))
          (MkSystemState ambient cells) after OInsertTag check) of
        MkForeignInsertPlanView absent _ => absent
