module DGamma.L2R65AttachedDiscipline

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R65FreshProtocol
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65ChildReleaseLead

import DGamma.L2R53Publisher
import DGamma.L2R65FreshRanks
import DGamma.L2R65RootEightTape
import DGamma.L2R65FreshRootHistory

%default total
%unbound_implicits off

||| Native discipline for the same local tape as the Root8 certificates:
||| Begin, actual child yield, Finish, child controls, and ranked Root8
||| insertion. This does not re-license historical R54 registrations.
export
0 freshAttachedDiscipline : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) ->
  RegistrationDiscipline freshProtocol (fst fixtureDictionaries)
    (appendTransitions (freshRootHistory episode) (rootEightTape born))
freshAttachedDiscipline episode born = RegistrationDisciplineStep
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 6) LBeginTag (earlyApplicationChecked (opening episode))) _ ()
  (RegistrationDisciplineStep childEdge _
    (childYield (birth episode), ChildRetiredBeforeParent (ChildRetiresLater finishEdge _ notRecovery
      (ChildRetiresNow retireEdge _ Refl)))
    (RegistrationDisciplineStep finishEdge _ () (RegistrationDisciplineStep retireEdge _ ()
      (onReleaseHead (\route => RegistrationDiscipline freshProtocol (fst fixtureDictionaries)
        (appendTransitions (nativeRemovalPrefix route) (rootEightTape born))) (childRoute (released episode))
        (\checked, tail => RegistrationDisciplineStep
          (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 7) ORemoveTag checked) _ ()
          (onReleaseBoundary (\rest => RegistrationDiscipline freshProtocol (fst fixtureDictionaries)
            (appendTransitions (nativeRemovalPrefix rest) (rootEightTape born))) tail
            (\_ => RegistrationDisciplineStep (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
              (OInsert 8 Root (publishingRoot True)) OInsertTag (earlyApplicationChecked born)) NoTransitions
              (0 ** Refl) RegistrationDisciplineEnd)))))))
  where
    childEdge : Transition (earlyApplicationFinal (opening episode)) (childBorn (birth episode))
    childEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert 7 (ChildOf 6) (anchorComponent True)) OInsertTag (childInserted (birth episode))

    finishEdge : Transition (childBorn (birth episode)) (finishEnd (finish episode))
    finishEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 6) LFinishTag (ownerFinished (finish episode))

    retireEdge : Transition (finishEnd (finish episode)) (MkSystemState (releaseWorld (released episode)) (releaseCells (released episode)))
    retireEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 7) ORetireTag (childRetired (released episode))

    0 notRecovery : ParentRecoveryStep 6 finishEdge -> Void
    notRecovery (ParentLeaves Refl) impossible
    notRecovery (ParentDivertsBefore Refl) impossible
    notRecovery (ParentDivertsAfter _ Refl) impossible
    notRecovery (ParentRaises _ Refl) impossible
