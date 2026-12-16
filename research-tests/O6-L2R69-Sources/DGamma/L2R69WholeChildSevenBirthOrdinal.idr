module DGamma.L2R69WholeChildSevenBirthOrdinal

import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18ReleaseInterval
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
import DGamma.L2R61ReturnedBaseLength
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

||| Count the exact Child7 registration prefix: the returned 14-edge
||| base, five real publication/arrival edges, and owner6's Begin.
export
0 wholeChildSevenBirthOrdinal : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  registrationOrdinal (wholeChildSevenBirth returned life positive) = 20
wholeChildSevenBirthOrdinal returned life positive = trans
  (releaseAppendCount (returnedArrivalPrefix returned life arrived)
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 6) LBeginTag
      (earlyApplicationChecked (opening episode))) NoTransitions))
  (cong (+ 1) (trans (releaseAppendCount (canonicalWhole publishingReadySource returned)
    (appendTransitions (rootFivePublicationTape life) (arrivalTape arrived))) (cong (+ 5) (returnedBaseLength returned))))
  where
    0 episode : ReleasedEpisode (pubEnd life) (pubCell life)
    episode = releasedEpisode positive

    0 arrived : OwnerArrival (pubEnd life) (pubCell life)
    arrived = arrival episode
