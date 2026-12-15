module DGamma.L2R69RootEightTerminalCuts

import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32ProductionCut
import DGamma.L2R32RouteBirths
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
import DGamma.L2R65ChildBirth
import DGamma.L2R65ChildRelease
import DGamma.L2R65ChildReleaseLead
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65RootEightTape
import DGamma.L2R66PositiveAttachment
import DGamma.L2R66ReleaseTrueFree
import DGamma.L2R66ReturnedArrivalPrefix
import DGamma.L2R66WholeAttachmentTape
import DGamma.L2R66WholeEightBarrier
import DGamma.L2R66WholeEightOccurrence
import DGamma.L2R66WholeEightPrefix
import DGamma.L2R69CheckedRootSingletonCuts
import DGamma.Metatheory
import Data.DPair
import Data.Fin
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Root8's real checked singleton after the actual Child7 Remove.
||| Its free/fresh guard comes directly from the native insertion.
export
0 rootEightTerminalCuts : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  NativeCutFacts (RootBirthAtCut (fst fixtureDictionaries) (snd fixtureDictionaries))
    (wholeEightPrefix returned life (releasedEpisode positive)) (rootEightTape (rootEight positive))
rootEightTerminalCuts returned life positive = checkedRootSingletonCuts (fst fixtureDictionaries) (snd fixtureDictionaries)
  (wholeEightPrefix returned life (releasedEpisode positive)) 8 (publishingRoot True) OInsertTag
  (earlyApplicationChecked (rootEight positive)) (wholeEightBarrier returned life (releasedEpisode positive))
