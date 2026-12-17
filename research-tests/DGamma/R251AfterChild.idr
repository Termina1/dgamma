module DGamma.R251AfterChild

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R251SerialEpisode
import DGamma.R251AfterParent
import DGamma.R251ChildEpisode
import DGamma.R251FinishEpisode

%default total
%unbound_implicits off

||| Native cut 8 reached by appending the complete child tile.
public export
0 r251AfterChild : Transitions (r250Cut 0) (r250Cut 8)
r251AfterChild = appendTransitions (appendTransitions r251AfterParent
  (MoreTransitions (beginTransition (episodeBegin r251ChildEpisode)) (episodeBody r251ChildEpisode))) NoTransitions
