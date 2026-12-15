module DGamma.R250PairedReductions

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
import Data.Maybe
import Decidable.Equality
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.R249ClosingFreeDone
import DGamma.R250ReachedReplayBundle
import DGamma.R250PairedAligned
import DGamma.R250PairedDiscipline
import DGamma.R250SourceTerminal
import DGamma.R250PairedNoClosing

%default total
%unbound_implicits off

||| Independently derive each real deletion Done capital. Both tapes retain
||| their actual generated birth; no withdrawal or sorting is performed.
public export
0 r250PairedReductions : (side : Bool) -> ClosingFreeReduction Nat R45Key Unit String R45Value
  r45Protocol r45NameEq r45KeyEq (r250PairedTape side)
r250PairedReductions side = r249ClosingFreeDone r45Protocol r45NameEq r45KeyEq (r250PairedTape side)
  (r250ReachedReplayBundle (MkReachedFromEmpty (r250Cut 0) (r250PairedTape side) (r250PairedAligned side) Refl Refl)
    (r250PairedDiscipline side) (fst r250SourceTerminal) (fst (snd r250SourceTerminal)) (snd (snd r250SourceTerminal)))
  (r250PairedNoClosing side)
