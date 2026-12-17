module DGamma.R250SourceAligned

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250SourceTrace
import Data.Fin
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Fix the evaluator dictionaries on the actual source, including its
||| registration edge and each native Begin/Finish branch.
public export
0 r250SourceAligned : AlignedTransitions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r250SourceTrace
r250SourceAligned =
  AlignedStep (OInsert 0 Root r45Parent) OInsertTag Refl _
    (AlignedStep (OInsert 1 Root r45Child) OInsertTag Refl _
      (AlignedStep (OInsert 2 Root r45Child) OInsertTag Refl _
        (AlignedStep (LBegin 0) LBeginTag Refl _
          (AlignedStep (OInsert 3 (ChildOf 0) r45Child) OInsertTag Refl _
            (AlignedStep (LAdvance 0) LFinishTag Refl _
              (AlignedStep (LBegin 3) LBeginTag Refl _
              (AlignedStep (LAdvance 3) LFinishTag Refl _
              (AlignedStep (LBegin 1) LBeginTag Refl _
              (AlignedStep (LAdvance 1) LFinishTag Refl _
              (AlignedStep (LBegin 2) LBeginTag Refl _
              (AlignedStep (LAdvance 2) LFinishTag Refl _
              AlignedEnd)))))))))))
