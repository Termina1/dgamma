module DGamma.R251LastRootLeading

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R251SerialEpisode
import DGamma.R251AfterChild
import DGamma.R251FirstMovedEpisode

%default total
%unbound_implicits off

||| Thread the cursor to the last root on its own native tape.
public export
0 r251LastRootLeading : (side : Bool) -> Transitions (r250Cut 0) (episodeEndState (r251FirstMovedEpisode side))
r251LastRootLeading side = appendTransitions (appendTransitions r251AfterChild
  (MoreTransitions (beginTransition (episodeBegin (r251FirstMovedEpisode side)))
    (episodeBody (r251FirstMovedEpisode side)))) NoTransitions
