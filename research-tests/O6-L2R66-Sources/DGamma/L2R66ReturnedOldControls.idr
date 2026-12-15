module DGamma.L2R66ReturnedOldControls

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
import DGamma.L2R66ClearOldRoot

%default total
%unbound_implicits off

||| Take the two checked controls on the route in the very returned base
||| and immediately after its matching publication life.
export
0 returnedOldControls : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  OldRootControls (pubEnd life)
returnedOldControls (_ ** actual) life =
  clearOldRoot (reorderedRoute (nativeReturn actual)) life (sourceValid publishingReadySource)
