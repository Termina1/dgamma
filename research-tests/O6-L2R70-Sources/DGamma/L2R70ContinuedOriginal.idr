module DGamma.L2R70ContinuedOriginal

import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R53NativePublisher
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R54OriginalRootFive
import DGamma.L2R65ChildBirth
import DGamma.L2R65ChildRelease
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65YieldingOwner
import DGamma.L2R70OriginalEight
import DGamma.L2R70OriginalReleased
import DGamma.Metatheory
import Data.DPair
import Data.Fin
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| The closed native original run now reaches the new Root8 birth.
||| Preserve the independent R54 publication, not a return-side rebuild.
export
0 continuedOriginal :
  (life : PublishedRootLife 5 False (publishingRootCut 2) **
   episode : ReleasedEpisode (pubEnd life) (pubCell life) **
   born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag **
    lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      @{fst fixtureDictionaries} 8 (registry (earlyApplicationFinal born)) = Just (freshFiber (publishingRoot True) Root))
continuedOriginal = case originalRootFivePublication of
  (life ** _) => (life ** originalReleased life ** originalEight life (originalReleased life))
