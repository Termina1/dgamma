module DGamma.R250NativeEndCut

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O20AllNameSynchronizationSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R248ReplaySpanAllNameCut
import DGamma.R250NativeCuts
import DGamma.R250SourceTrace
import DGamma.R250SourceAligned
import DGamma.R250SourceReached
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Both checked native endpoints have the very same state index, so
||| two actual reflexive endpoint legs give the complete all-name cut.
public export
0 r250NativeEndCut : O20AllNameCut Nat R45Key Unit String R45Value r45NameEq identityNameBijection (r250Cut 12) (r250Cut 12)
r250NativeEndCut = r248ReplaySpanAllNameCut r45NameEq r45KeyEq sameEnd sameEnd
  where
    0 sameEnd : RelationalReplayEndpoint Nat R45Key Unit String R45Value r45NameEq r45KeyEq (r250Cut 12) (r250Cut 12)
    sameEnd = relationalReplayEndpointReflexiveSpike r45NameEq r45KeyEq (r250Cut 12)
      (alignedTraceWellFormedEnd r45NameEq r45KeyEq r250SourceTrace r250SourceAligned
        (reachInitialWellFormed r250SourceReached))
