module DGamma.R251NativeAfterParent

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250MovedSuffix
import DGamma.R251SerialEpisode
import DGamma.R251ChildEpisode
import DGamma.R251FinishEpisode

%default total
%unbound_implicits off

||| Child's exact native opening and body followed by the chosen native suffix.
public export
0 r251NativeAfterParent : Bool -> Transitions (r250Cut 6) (r250Cut 12)
r251NativeAfterParent side = MoreTransitions (beginTransition (episodeBegin r251ChildEpisode))
  (appendTransitions (episodeBody r251ChildEpisode) (r250MovedSuffix side))
