module DGamma.L2R66ReturnedAttachmentQuiet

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

import DGamma.CP3
import DGamma.L2R65ArrivalQuiet
import DGamma.L2R66AppendNoLifecycle
import DGamma.L2R66ReturnedBaseNoLifecycle
import DGamma.L2R66PublicationNoLifecycle
import DGamma.L2R66ReturnedArrivalPrefix

%default total
%unbound_implicits off

||| Owner6 has no earlier lifecycle on the whole actual prefix, including
||| the returned R54 base. This discharges the located-block premise.
export
0 returnedAttachmentQuiet : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (arrived : OwnerArrival (pubEnd life) (pubCell life)) -> NoLifecycleBy 6 (returnedArrivalPrefix returned life arrived)
returnedAttachmentQuiet returned life arrived = appendNoLifecycle (returnedBaseNoLifecycle returned 6 zeroSix)
  (appendNoLifecycle (publicationNoLifecycle life 6 fiveSix) (arrivalQuiet arrived))
  where
    0 zeroSix : Not (the Nat 0 = 6)
    zeroSix Refl impossible

    0 fiveSix : Not (the Nat 5 = 6)
    fiveSix Refl impossible
