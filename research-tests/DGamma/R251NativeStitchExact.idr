module DGamma.R251NativeStitchExact

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250MovedSuffix
import DGamma.R250PairedTape
import DGamma.R251SerialEpisode
import DGamma.R251FinishEpisode
import DGamma.R251RootLeading
import DGamma.R251ParentEpisode
import DGamma.R251ChildEpisode
import DGamma.R251NativeAfterParent
import DGamma.R251NativeAfterRoots
import Data.Fin

%default total
%unbound_implicits off

||| Same original native tape, not just an equal action word. Both sides
||| reduce the common eight-edge prefix and leave the identical suffix.
public export
0 r251NativeStitchExact : (side : Bool) ->
  appendTransitions r251RootLeading (r251NativeAfterRoots side) = r250PairedTape side
r251NativeStitchExact side = Refl
