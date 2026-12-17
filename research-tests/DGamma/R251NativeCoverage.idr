module DGamma.R251NativeCoverage

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R221BABlockShape
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250RightFirstCuts
import DGamma.R250MovedSuffix
import DGamma.R250PairedTape
import DGamma.R251ReadJust
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Inspect every authentic native action, including the shared root
||| orchestration and the parent yield; every lifecycle owner is covered.
public export
0 r251NativeCoverage : (side : Bool) ->
  LifecycleActorsCovered (if side then [0,3,2,1] else [0,3,1,2]) (r250PairedTape side)
r251NativeCoverage False = fst (r251ReadJust (r221CheckCoverage r45NameEq [0,3,1,2] (r250PairedTape False)) Refl)
r251NativeCoverage True = fst (r251ReadJust (r221CheckCoverage r45NameEq [0,3,2,1] (r250PairedTape True)) Refl)
