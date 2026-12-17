module DGamma.R250PairedAligned

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250RightFirstCuts
import DGamma.R250MovedSuffix
import DGamma.R250PairedTape
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Each whole execution keeps the same dictionaries and the actual
||| native tags from its own suffix. The genuine endpoint index is shared.
public export
0 r250PairedAligned : (side : Bool) ->
  AlignedTransitions Nat R45Key Unit String R45Value r45NameEq r45KeyEq (r250PairedTape side)
r250PairedAligned side =
  AlignedStep (OInsert 0 Root r45Parent) OInsertTag Refl _
    (AlignedStep (OInsert 1 Root r45Child) OInsertTag Refl _
      (AlignedStep (OInsert 2 Root r45Child) OInsertTag Refl _
        (AlignedStep (LBegin 0) LBeginTag Refl _
          (AlignedStep (OInsert 3 (ChildOf 0) r45Child) OInsertTag Refl _
            (AlignedStep (LAdvance 0) LFinishTag Refl _
              (AlignedStep (LBegin 3) LBeginTag Refl _
              (AlignedStep (LAdvance 3) LFinishTag Refl _
              (tailAligned side))))))))
  where
    0 tailAligned : (rightFirst : Bool) ->
      AlignedTransitions Nat R45Key Unit String R45Value r45NameEq r45KeyEq (r250MovedSuffix rightFirst)
    tailAligned False = AlignedStep (LBegin 1) LBeginTag Refl _
      (AlignedStep (LAdvance 1) LFinishTag Refl _
        (AlignedStep (LBegin 2) LBeginTag Refl _ (AlignedStep (LAdvance 2) LFinishTag Refl _ AlignedEnd)))
    tailAligned True = AlignedStep (LBegin 2) LBeginTag Refl _
      (AlignedStep (LAdvance 2) LFinishTag Refl _
        (AlignedStep (LBegin 1) LBeginTag Refl _ (AlignedStep (LAdvance 1) LFinishTag Refl _ AlignedEnd)))
