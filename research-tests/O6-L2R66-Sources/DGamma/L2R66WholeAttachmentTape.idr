module DGamma.L2R66WholeAttachmentTape

import Data.DPair
import Data.Fin
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Native
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource

import DGamma.L2R53NativePublisher
import DGamma.Metatheory
import DGamma.L2R54PublicationTape
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ArrivalTape

import DGamma.L2R41ReleasePhase
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65ChildReleaseLead
import DGamma.L2R66ReturnedArrivalPrefix

import DGamma.L2R65RootEightTape
import DGamma.L2R66PositiveAttachment
import DGamma.L2R66WholeEightPrefix

%default total
%unbound_implicits off

||| The complete reached trace from the original empty start through the
||| attached Root8 birth, with no fabricated comparison trajectory.
public export
0 wholeAttachmentTape : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  Transitions (siblingState 0) (earlyApplicationFinal (rootEight positive))
wholeAttachmentTape returned life positive = appendTransitions
  (wholeEightPrefix returned life (releasedEpisode positive)) (rootEightTape (rootEight positive))
