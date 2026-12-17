module DGamma.R254OriginalActionWord

import DGamma.CP3
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.Metatheory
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

||| Label observation of the only original tape. The Child3 insert and
||| Root4 birth are both retained and no intermediate execution is defined.
public export
0 r254OriginalActionWord : o19ActionWord r252TripleTape =
  [OInsert 0 Root r45Parent, OInsert 1 Root r45Child, OInsert 2 Root r45Child,
   LBegin 0, OInsert 3 (ChildOf 0) r45Child, LAdvance 0, LBegin 3, LAdvance 3,
   OInsert 4 Root r45Child, LBegin 1, LAdvance 1, LBegin 2, LAdvance 2, LBegin 4, LAdvance 4]
r254OriginalActionWord = Refl
