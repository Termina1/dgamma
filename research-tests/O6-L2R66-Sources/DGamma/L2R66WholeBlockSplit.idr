module DGamma.L2R66WholeBlockSplit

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

%default total
%unbound_implicits off

||| Reassociate these exact transitions into the native located-block
||| producer's presentation. This is a tape equation, not state equality.
export
0 wholeBlockSplit : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  wholeAttachmentTape returned life positive =
  appendTransitions (returnedArrivalPrefix returned life (arrival (releasedEpisode positive)))
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 6) LBeginTag
      (earlyApplicationChecked (opening (releasedEpisode positive))))
      (appendTransitions (attachedBodyTape (releasedEpisode positive) (rootEight positive)) NoTransitions))
wholeBlockSplit returned life positive =
  trans (appendTransitionsAssociative (appendTransitions prior (MoreTransitions beginEdge lead)) removal rootTail)
    (trans (appendTransitionsAssociative prior (MoreTransitions beginEdge lead) (appendTransitions removal rootTail))
      (cong (\tape => appendTransitions prior (MoreTransitions beginEdge tape))
        (trans (sym (appendTransitionsAssociative lead removal rootTail))
          (sym (dropEnd (attachedBodyTape episode (rootEight positive)))))))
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

    0 rootTail : Transitions
      (the St (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode)))))
      (earlyApplicationFinal (rootEight positive))
    rootTail = rootEightTape (rootEight positive)

    0 dropEnd : {first, last : St} -> (tape : Transitions first last) -> appendTransitions tape NoTransitions = tape
    dropEnd NoTransitions = Refl
    dropEnd (MoreTransitions edge rest) = cong (MoreTransitions edge) (dropEnd rest)
