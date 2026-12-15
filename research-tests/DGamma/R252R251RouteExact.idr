module DGamma.R252R251RouteExact

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250PairedInputs
import DGamma.R250PairedTape
import DGamma.R251NativeCapital
import DGamma.R251NativeMappedSupports
import DGamma.R252OrderRoute
import DGamma.R252PlanOrderRoute
import DGamma.R252R251CanonicalQuery
import DGamma.R252R251CanonicalSelected
import DGamma.R252R251MappedRoute
import Data.List
import Data.Maybe

%default total
%unbound_implicits off

||| The actual new return's route is exactly the planned singleton at
||| these two real mapped words. This does not claim two native moves.
public export
0 r252R251RouteExact : fst (fst r252R251CanonicalSelected) =
  R252OrderNext (map (renameBackward (currentNameBijection (endpointRenaming (fst r250PairedInputs))))
    (supportOrder (canonicalSchedule (r251NativeCapital True)))) R252OrderDone
r252R251RouteExact = justInjective (trans (sym (fst (snd (fst r252R251CanonicalSelected)))) r252R251MappedRoute)
