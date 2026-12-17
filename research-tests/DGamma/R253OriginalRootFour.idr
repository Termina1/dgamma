module DGamma.R253OriginalRootFour

import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.Metatheory
import DGamma.R249LocatePhysicalRead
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
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.Fin
import Data.List
import Data.List.Elem
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Root4's literal birth in the sole original tape, with its native ordinal.
public export
0 r253OriginalRootFour :
  (hit : LocatedActionOccurrence (OInsert 4 Root r45Child) r252TripleTape ** locatedActionOrdinal hit = 8)
r253OriginalRootFour = r249LocatePhysicalRead r252TripleTape 8 (OInsert 4 Root r45Child) Refl
