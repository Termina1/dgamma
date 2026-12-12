module DGamma.L2R51ActualWholeCrossing

import Builtin
import Prelude.Basics
import Prelude.Types
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R50SiblingContinuation
import DGamma.L2R50SiblingSchedule
import DGamma.L2R51ActualCrossing
import DGamma.L2R51RouteCrossing
import DGamma.L2R51WholeCrossingSplices

%default total
%unbound_implicits off

||| Actual cut-10 split through both full prepared life continuations.
||| It carries the independent Root4/Root5 and Begin/Finish suffixes,
||| not a zero-step finite derivation based at the new trace.
export
0 r44WholeCrossingSplices : PreparedCrossingSplices r44LocatedRemovalCrossing r44ActualOriginalLives r44ActualReturnedLives
r44WholeCrossingSplices = framePreparedCrossingSplices r44LocatedRemovalCrossing r44ActualOriginalLives r44ActualReturnedLives
