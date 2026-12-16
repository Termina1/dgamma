module DGamma.L2R66WholeEightPrefix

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

%default total
%unbound_implicits off

||| Entire physical prefix before Root8. Its last segment is the same
||| singleton Child7 Remove from which the attached birth was produced.
public export
0 wholeEightPrefix : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (episode : ReleasedEpisode (pubEnd life) (pubCell life)) ->
  Transitions (siblingState 0)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
wholeEightPrefix returned life episode = appendTransitions
  (appendTransitions (returnedArrivalPrefix returned life (arrival episode))
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 6) LBeginTag
      (earlyApplicationChecked (opening episode))) (childReleaseLead episode)))
  (nativeRemovalPrefix (childRoute (released episode)))
