module DGamma.L2R66ReleasedEightAbsent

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
import DGamma.L2R66OldRootControls
import DGamma.L2R65OwnerArrival
import DGamma.L2R65PublicationForeignRow
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R66ReturnedEightAbsent
import DGamma.L2R66ReleaseForeignRow

%default total
%unbound_implicits off

||| Root8's name remains fresh at the actual Child7 Remove result.
export
0 releasedEightAbsent : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (episode : ReleasedEpisode (pubEnd life) (pubCell life)) ->
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} 8 (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))) = Nothing
releasedEightAbsent returned life episode = trans (releaseForeignRow episode 8 eightFour eightSix eightSeven)
  (trans (publicationForeignRow life 8 eightFive) (returnedEightAbsent returned))
  where
    0 eightFour : Not (the Nat 8 = 4)
    eightFour Refl impossible

    0 eightFive : Not (the Nat 8 = 5)
    eightFive Refl impossible

    0 eightSix : Not (the Nat 8 = 6)
    eightSix Refl impossible

    0 eightSeven : Not (the Nat 8 = 7)
    eightSeven Refl impossible
