module DGamma.R250CommonPrefix

import DGamma.Calculus
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import Data.Fin

%default total
%unbound_implicits off

||| The authentic eight-edge shared prefix, used at its exact reached cut.
||| The parent and its child are both active before either moved root begins.
public export
0 r250WithCommonPrefix : {final : SystemState Nat R45Key R45Value Unit String} ->
  Transitions (r250Cut 8) final -> Transitions (r250Cut 0) final
r250WithCommonPrefix continuation =
  MoreTransitions (r250NativeEdge FZ)
    (MoreTransitions (r250NativeEdge (FS FZ))
      (MoreTransitions (r250NativeEdge (FS (FS FZ)))
        (MoreTransitions (r250NativeEdge (FS (FS (FS FZ))))
          (MoreTransitions (r250NativeEdge (FS (FS (FS (FS FZ)))))
            (MoreTransitions (r250NativeEdge (FS (FS (FS (FS (FS FZ))))))
              (MoreTransitions (r250NativeEdge (FS (FS (FS (FS (FS (FS FZ)))))))
                (MoreTransitions (r250NativeEdge (FS (FS (FS (FS (FS (FS (FS FZ)))))))) continuation)))))))
