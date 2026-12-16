module DGamma.L2R70OriginalEight

import Data.DPair
import Data.Fin
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R53NativePublisher
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R65ChildBirth
import DGamma.L2R65ChildRelease
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OwnerFinished
import DGamma.L2R65YieldingOwner
import DGamma.L2R65PublicationForeignRow
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R66CertifiedRootEight
import DGamma.L2R66ReleaseForeignRow
import DGamma.L2R66RosterHasName
import DGamma.L2R70OriginalNameAbsent

%default total
%unbound_implicits off

||| Perform the exact external Root8 insertion at the actual original
||| singleton Child7 Remove result, using its own proven fresh name.
export
0 originalEight : (life : PublishedRootLife 5 False (publishingRootCut 2)) ->
  (episode : ReleasedEpisode (pubEnd life) (pubCell life)) ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag **
    lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      @{fst fixtureDictionaries} 8 (registry (earlyApplicationFinal born)) = Just (freshFiber (publishingRoot True) Root))
originalEight life episode = certifiedRootEight episode (trans (releaseForeignRow episode 8 eightFour eightSix eightSeven)
  (trans (publicationForeignRow life 8 eightFive) (originalNameAbsent 8 Refl)))
  where
    0 eightFour : Not (the Nat 8 = 4)
    eightFour Refl impossible

    0 eightFive : Not (the Nat 8 = 5)
    eightFive Refl impossible

    0 eightSix : Not (the Nat 8 = 6)
    eightSix Refl impossible

    0 eightSeven : Not (the Nat 8 = 7)
    eightSeven Refl impossible
