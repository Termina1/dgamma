module DGamma.L2R65AfterPublicationDiscipline

import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R53Publisher
import DGamma.L2R64FalseObserver
import DGamma.L2R65YieldingOwner
import DGamma.L2R65FreshRanks
import DGamma.L2R65FreshProtocol
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65ArrivalTape
import DGamma.L2R65RootEightTape
import DGamma.L2R65FreshRootHistory
import DGamma.L2R65AttachedDiscipline

%default total
%unbound_implicits off

||| All post-publication edges of the successful branch meet the new
||| protocol: real root6 rank, child yield and inverse, and root8 rank.
||| No protocol compatibility is asserted before the publication cut.
export
0 afterPublicationDiscipline : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) ->
  RegistrationDiscipline freshProtocol (fst fixtureDictionaries)
    (appendTransitions (arrivalTape (arrival episode)) (appendTransitions (freshRootHistory episode) (rootEightTape born)))
afterPublicationDiscipline episode born = RegistrationDisciplineStep
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 4) ORetireTag (oldRetired (arrival episode))) _ ()
  (RegistrationDisciplineStep (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 4) ORemoveTag
    (oldRemoved (arrival episode))) _ ()
    (RegistrationDisciplineStep (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 6 Root yieldingOwner) OInsertTag
      (ownerInserted (arrival episode))) _ (1 ** Refl) (freshAttachedDiscipline episode born)))
