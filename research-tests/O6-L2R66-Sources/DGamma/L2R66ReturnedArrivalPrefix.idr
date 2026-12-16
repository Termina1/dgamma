module DGamma.L2R66ReturnedArrivalPrefix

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

%default total
%unbound_implicits off

||| Prefix of the whole reached trace: the actual R54 return, the two
||| real publication edges and the three actual owner-arrival controls.
public export
0 returnedArrivalPrefix : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (arrived : OwnerArrival (pubEnd life) (pubCell life)) -> Transitions (siblingState 0) (ownerBorn arrived)
returnedArrivalPrefix returned life arrived =
  appendTransitions (canonicalWhole publishingReadySource returned)
    (appendTransitions (rootFivePublicationTape life) (arrivalTape arrived))
