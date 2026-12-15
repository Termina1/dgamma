module DGamma.L2R66ReturnedReleasedEpisode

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
import DGamma.L2R66ReturnedSevenAbsent
import DGamma.L2R66ReturnedArrival
import DGamma.L2R66ArrivalTrueDecision
import DGamma.L2R66CertifiedReleasedEpisode

%default total
%unbound_implicits off

||| For a returned base and its indexed real publication life, certify
||| the successful native episode through Child7 Remove without assuming
||| a positive result of the older opaque returned attempt.
export
0 returnedReleasedEpisode : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  ReleasedEpisode (pubEnd life) (pubCell life)
returnedReleasedEpisode returned life =
  certifiedReleasedEpisode arrived (arrivalTrueDecision returned life arrived)
    (trans (publicationForeignRow life 7 sevenFive) (returnedSevenAbsent returned))
  where
    arrived : OwnerArrival (pubEnd life) (pubCell life)
    arrived = returnedArrival returned life

    0 sevenFive : Not (the Nat 7 = 5)
    sevenFive Refl impossible
