module DGamma.L2R70OriginalControls

import Data.Fin
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R39ParentStem
import DGamma.L2R44CanonicalRun
import DGamma.L2R53NativePublisher
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R66ClearOldRoot
import DGamma.L2R66OldRootControls

%default total
%unbound_implicits off

||| Independently Retire and Remove old Root4 at the real original
||| publisher's successor. The route is the original [1,2], not a return.
export
0 originalControls : (life : PublishedRootLife 5 False (publishingRootCut 2)) -> OldRootControls (pubEnd life)
originalControls life = clearOldRoot publishingOriginalRoute life (sourceValid publishingReadySource)
