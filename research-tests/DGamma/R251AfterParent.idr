module DGamma.R251AfterParent

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R251SerialEpisode
import DGamma.R251RootLeading
import DGamma.R251ParentEpisode

%default total
%unbound_implicits off

||| Native cursor before Child3 Begin, obtained by appending Parent0.
public export
0 r251AfterParent : Transitions (r250Cut 0) (r250Cut 6)
r251AfterParent = appendTransitions (appendTransitions r251RootLeading
  (MoreTransitions (beginTransition (episodeBegin r251ParentEpisode)) (episodeBody r251ParentEpisode))) NoTransitions
