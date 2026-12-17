module DGamma.R251LastRootTrace

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R251SerialEpisode
import DGamma.R251FirstMovedEpisode
import DGamma.R251LastMovedEpisode

%default total
%unbound_implicits off

||| Native two-edge tail, at the end state owned by its own final tile.
public export
0 r251LastRootTrace : (side : Bool) -> Transitions (episodeEndState (r251FirstMovedEpisode side))
  (episodeEndState (r251LastMovedEpisode side))
r251LastRootTrace side = MoreTransitions (beginTransition (episodeBegin (r251LastMovedEpisode side)))
  (episodeBody (r251LastMovedEpisode side))
