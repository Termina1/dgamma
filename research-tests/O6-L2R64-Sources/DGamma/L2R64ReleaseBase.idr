module DGamma.L2R64ReleaseBase

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.L2R60NativeRemovalPrefix

%default total
%unbound_implicits off

||| Use the real empty-registry Parent0 stem and both native Remove edges
||| of its original [1,2] route. Neither historical root birth is copied:
||| a different, checked post-release continuation will start at cut 12.
public export
0 releaseBase : Transitions (siblingState 0) (siblingState 12)
releaseBase = appendTransitions siblingPrefix (nativeRemovalPrefix siblingOriginalRoute)
