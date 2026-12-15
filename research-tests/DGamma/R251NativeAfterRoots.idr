module DGamma.R251NativeAfterRoots

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R251SerialEpisode
import DGamma.R251ParentEpisode
import DGamma.R251NativeAfterParent

%default total
%unbound_implicits off

||| Native continuation from cut 3, keeping the parent yield at its own site.
public export
0 r251NativeAfterRoots : Bool -> Transitions (r250Cut 3) (r250Cut 12)
r251NativeAfterRoots side = MoreTransitions (beginTransition (episodeBegin r251ParentEpisode))
  (appendTransitions (episodeBody r251ParentEpisode) (r251NativeAfterParent side))
