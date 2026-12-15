module DGamma.L2R66AttachReturnedEpisode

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
import DGamma.L2R65ProveRootEightCapital
import DGamma.L2R66ReleasedEightAbsent
import DGamma.L2R66CertifiedRootEight
import DGamma.L2R66PositiveAttachment

%default total
%unbound_implicits off

||| Use the checked Root8 birth and conserve the exact release seed of
||| this episode. The local capital holds both ATTACH and least placement.
export
0 attachReturnedEpisode : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (episode : ReleasedEpisode (pubEnd life) (pubCell life)) -> PositiveAttachment (pubEnd life) (pubCell life)
attachReturnedEpisode returned life episode =
  case certifiedRootEight episode (releasedEightAbsent returned life episode) of
    (born ** found) => MkPositiveAttachment episode born found (proveRootEightCapital episode born)
