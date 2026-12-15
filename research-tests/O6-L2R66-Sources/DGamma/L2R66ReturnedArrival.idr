module DGamma.L2R66ReturnedArrival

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
import DGamma.L2R66ReturnedSixAbsent
import DGamma.L2R66OldRootForeignRow
import DGamma.L2R66ReturnedOldControls
import DGamma.L2R66CertifiedOwnerArrival

%default total
%unbound_implicits off

||| There is a native owner6 arrival, not a Maybe, for the matching
||| publisher on this returned base. The negative read is from that base.
export
0 returnedArrival : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  OwnerArrival (pubEnd life) (pubCell life)
returnedArrival returned life = certifiedOwnerArrival life controls
  (trans (oldRootForeignRow controls 6 sixFour)
    (trans (publicationForeignRow life 6 sixFive) (returnedSixAbsent returned)))
  where
    controls : OldRootControls (pubEnd life)
    controls = returnedOldControls returned life

    0 sixFour : Not (the Nat 6 = 4)
    sixFour Refl impossible

    0 sixFive : Not (the Nat 6 = 5)
    sixFive Refl impossible
