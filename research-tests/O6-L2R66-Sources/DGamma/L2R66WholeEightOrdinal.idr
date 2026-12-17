module DGamma.L2R66WholeEightOrdinal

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

import DGamma.CP3
import DGamma.L2R66WholeAttachmentTape

import DGamma.L2R65AttachedBodyTape

import DGamma.CP5O19CartesianLengthSpike
import DGamma.L2R66WholeEightOccurrence

%default total
%unbound_implicits off

||| The independent located birth and the ATTACH block offset use the
||| same physical ordinal on the actual whole trace.
export
0 wholeEightOrdinal : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  locatedActionOrdinal (wholeEightOccurrence returned life positive) =
  transitionCount (returnedArrivalPrefix returned life (arrival (releasedEpisode positive))) +
    S (transitionCount (appendTransitions (childReleaseLead (releasedEpisode positive))
      (nativeRemovalPrefix (childRoute (released (releasedEpisode positive))))))
wholeEightOrdinal returned life positive = trans
  (cong transitionCount (appendTransitionsAssociative prior (MoreTransitions beginEdge lead) removal))
  (o19TransitionCountAppend prior (MoreTransitions beginEdge (appendTransitions lead removal)))
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    0 episode : ReleasedEpisode (pubEnd life) (pubCell life)
    episode = releasedEpisode positive

    0 prior : Transitions (siblingState 0) (ownerBorn (arrival episode))
    prior = returnedArrivalPrefix returned life (arrival episode)

    0 beginEdge : Transition (ownerBorn (arrival episode)) (earlyApplicationFinal (opening episode))
    beginEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 6) LBeginTag (earlyApplicationChecked (opening episode))

    0 lead : Transitions (earlyApplicationFinal (opening episode))
      (the St (MkSystemState (releaseWorld (released episode)) (releaseCells (released episode))))
    lead = childReleaseLead episode

    0 removal : Transitions (the St (MkSystemState (releaseWorld (released episode)) (releaseCells (released episode))))
      (the St (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode)))))
    removal = nativeRemovalPrefix (childRoute (released episode))
