module DGamma.R250PairedReadback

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
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.R250PairedTape
import DGamma.R250SourceTrace
import DGamma.R249ActionWord

%default total
%unbound_implicits off

||| The left native branch is the original source. Both four-edge
||| suffix words are read from their own typed tapes, not predicted.
public export
0 r250PairedReadback :
  (r250PairedTape False = r250SourceTrace,
   r249ActionWord (r250MovedSuffix False) = [LBegin 1, LAdvance 1, LBegin 2, LAdvance 2],
   r249ActionWord (r250MovedSuffix True) = [LBegin 2, LAdvance 2, LBegin 1, LAdvance 1])
r250PairedReadback = (Refl, Refl, Refl)
