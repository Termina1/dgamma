module DGamma.R250SourceChildBirth

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250SourceTrace
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The physical native insert is a located registration, at cut 4.
||| The before-state is the actual already-opened parent cut.
public export
0 r250SourceChildBirth :
  (birth : LocatedGeneratedRegistration 3 0 r45Child r250SourceTrace **
    (registrationOrdinal birth = 4, registrationBefore birth = r250Cut 4))
r250SourceChildBirth =
  (MkLocatedGeneratedRegistration (r250Cut 4) (r250Cut 5)
    (MoreTransitions (r250NativeEdge FZ)
      (MoreTransitions (r250NativeEdge (FS FZ))
        (MoreTransitions (r250NativeEdge (FS (FS FZ)))
          (MoreTransitions (r250NativeEdge (FS (FS (FS FZ)))) NoTransitions))))
    (r250NativeEdge (FS (FS (FS (FS FZ)))))
    (MoreTransitions (r250NativeEdge (FS (FS (FS (FS (FS FZ))))))
      (MoreTransitions (r250NativeEdge (FS (FS (FS (FS (FS (FS FZ)))))))
        (MoreTransitions (r250NativeEdge (FS (FS (FS (FS (FS (FS (FS FZ))))))))
          (MoreTransitions (r250NativeEdge (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))
            (MoreTransitions (r250NativeEdge (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))
              (MoreTransitions (r250NativeEdge (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))
                (MoreTransitions (r250NativeEdge (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))
                  NoTransitions))))))) Refl Refl ** (Refl, Refl))
