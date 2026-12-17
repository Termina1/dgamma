module DGamma.R252TripleAfterRoots

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R251ChildEpisode
import DGamma.R251FinishEpisode
import DGamma.R251ParentEpisode
import DGamma.R251SerialEpisode
import DGamma.R252ThirdRootGap
import DGamma.R252TripleCut
import DGamma.R252TripleTails

%default total
%unbound_implicits off

||| Shared parent and child episodes, then the actual Root4 insertion
||| and the three source lifecycles at the appended cursor.
public export
0 r252TripleAfterRoots : Transitions (r250Cut 3) (r252TripleCut 7)
r252TripleAfterRoots = MoreTransitions (beginTransition (episodeBegin r251ParentEpisode))
  (appendTransitions (episodeBody r251ParentEpisode)
    (MoreTransitions (beginTransition (episodeBegin r251ChildEpisode))
      (appendTransitions (episodeBody r251ChildEpisode) (appendTransitions r252ThirdRootGap (fst r252TripleTails)))))
