module DGamma.R250SourceTrace

import DGamma.Calculus
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import Data.Fin

%default total
%unbound_implicits off

||| Source schedule only. The opposite schedule must come from replay,
||| not from a second definition of this word with owners interchanged.
public export
0 r250SourceTrace : Transitions (r250Cut 0) (r250Cut 12)
r250SourceTrace = r250WithCommonPrefix
  (MoreTransitions (r250NativeEdge (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))
    (MoreTransitions (r250NativeEdge (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))
      (MoreTransitions (r250NativeEdge (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))
        (MoreTransitions (r250NativeEdge (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) NoTransitions))))
