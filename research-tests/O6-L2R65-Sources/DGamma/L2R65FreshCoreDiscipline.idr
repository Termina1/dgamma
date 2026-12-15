module DGamma.L2R65FreshCoreDiscipline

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

%default total
%unbound_implicits off

||| Native inverse provenance for the new registration: the actual Finish
||| is not recovery and the next edge retires Child7. This discipline is
||| for the new physical core, not for the historical R54 prefix.
export
0 freshCoreDiscipline : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  RegistrationDiscipline freshProtocol (fst fixtureDictionaries)
    (appendTransitions (childReleaseLead episode) (nativeRemovalPrefix (childRoute (released episode))))
freshCoreDiscipline episode = RegistrationDisciplineStep childEdge _
  (childYield (birth episode), ChildRetiredBeforeParent (ChildRetiresLater finishEdge _ notRecovery
    (ChildRetiresNow retireEdge _ Refl)))
  (RegistrationDisciplineStep finishEdge _ () (RegistrationDisciplineStep retireEdge _ ()
    (onReleaseHead (\route => RegistrationDiscipline freshProtocol (fst fixtureDictionaries) (nativeRemovalPrefix route))
      (childRoute (released episode)) (\checked, tail => RegistrationDisciplineStep
        (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 7) ORemoveTag checked) (nativeRemovalPrefix tail) ()
        (onReleaseBoundary (\rest => RegistrationDiscipline freshProtocol (fst fixtureDictionaries) (nativeRemovalPrefix rest))
          tail (\_ => RegistrationDisciplineEnd))))))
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
