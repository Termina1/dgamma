module DGamma.R252TripleAligned

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R251ChildEpisode
import DGamma.R251FinishEpisode
import DGamma.R251ParentEpisode
import DGamma.R251RootLeading
import DGamma.R251SerialEpisode
import DGamma.R252ThirdRootGap
import DGamma.R252TripleAfterRoots
import DGamma.R252TripleCut
import DGamma.R252TripleEpisodes
import DGamma.R252TripleTails
import DGamma.R252TripleTape
import Data.Fin
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Evaluator alignment on the exact tiled tape, including the intervening
||| external insertion. This is not alignment of a different realization.
public export
0 r252TripleAligned : AlignedTransitions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape
r252TripleAligned =
  AlignedStep (OInsert 0 Root r45Parent) OInsertTag Refl _ (
  AlignedStep (OInsert 1 Root r45Child) OInsertTag Refl _ (
  AlignedStep (OInsert 2 Root r45Child) OInsertTag Refl _ (
  AlignedStep (LBegin 0) LBeginTag Refl _ (
  AlignedStep (OInsert 3 (ChildOf 0) r45Child) OInsertTag Refl _ (
  AlignedStep (LAdvance 0) LFinishTag Refl _ (
  AlignedStep (LBegin 3) LBeginTag Refl _ (
  AlignedStep (LAdvance 3) LFinishTag Refl _ (
  AlignedStep (OInsert 4 Root r45Child) OInsertTag Refl _ (
  AlignedStep (LBegin 1) LBeginTag Refl _ (
  AlignedStep (LAdvance 1) LFinishTag Refl _ (
  AlignedStep (LBegin 2) LBeginTag Refl _ (
  AlignedStep (LAdvance 2) LFinishTag Refl _ (
  AlignedStep (LBegin 4) LBeginTag Refl _ (
  AlignedStep (LAdvance 4) LFinishTag Refl _ AlignedEnd))))))))))))))
