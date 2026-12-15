module DGamma.L2R69WholeChildSevenBirth

import DGamma.CP3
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
import DGamma.Metatheory
import Data.DPair
import Data.Fin
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Child7's genuine generated birth after the checked owner6 Begin.
||| The remainder preserves the Finish, Retire, Remove and Root8 tail.
public export
0 wholeChildSevenBirth : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  LocatedGeneratedRegistration 7 6 (anchorComponent True) (wholeAttachmentTape returned life positive)
wholeChildSevenBirth returned life positive = MkLocatedGeneratedRegistration
  (earlyApplicationFinal (opening episode)) (childBorn (birth episode))
  (openedSixPrefix returned life episode) childEdge rest Refl
  (trans (appendTransitionsAssociative prior (MoreTransitions beginEdge NoTransitions) (MoreTransitions childEdge rest))
    (trans (cong (\body => appendTransitions prior (MoreTransitions beginEdge body))
      (sym (appendNoTransitionsRight (attachedBodyTape episode (rootEight positive)))))
      (sym (wholeBlockSplit returned life positive))))
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    0 episode : ReleasedEpisode (pubEnd life) (pubCell life)
    episode = releasedEpisode positive

    0 prior : Transitions (siblingState 0) (ownerBorn (arrival episode))
    prior = returnedArrivalPrefix returned life (arrival episode)

    0 beginEdge : Transition (ownerBorn (arrival episode)) (earlyApplicationFinal (opening episode))
    beginEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 6) LBeginTag
      (earlyApplicationChecked (opening episode))

    0 childEdge : Transition (earlyApplicationFinal (opening episode)) (childBorn (birth episode))
    childEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 7 (ChildOf 6) (anchorComponent True))
      OInsertTag (childInserted (birth episode))

    0 retireEdge : Transition (finishEnd (finish episode))
      (the St (MkSystemState (releaseWorld (released episode)) (releaseCells (released episode))))
    retireEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 7) ORetireTag (childRetired (released episode))

    0 finishEdge : Transition (childBorn (birth episode)) (finishEnd (finish episode))
    finishEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 6) LFinishTag (ownerFinished (finish episode))

    0 rest : Transitions (childBorn (birth episode)) (earlyApplicationFinal (rootEight positive))
    rest = appendTransitions (appendTransitions (MoreTransitions finishEdge (MoreTransitions retireEdge NoTransitions))
      (nativeRemovalPrefix (childRoute (released episode)))) (rootEightTape (rootEight positive))
