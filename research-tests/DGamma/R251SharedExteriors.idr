module DGamma.R251SharedExteriors

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R247InspectOutsideLifecycle
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250RightFirstCuts
import DGamma.R250MovedSuffix
import DGamma.R251SerialEpisode
import DGamma.R251ChildEpisode
import DGamma.R251FinishEpisode
import DGamma.R251NativeAfterParent
import DGamma.R251ReadJust
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Read the exteriors of the two shared windows on each genuine suffix.
||| No lifecycle for their respective owner occurs after either window.
public export
0 r251SharedExteriors : (side : Bool) ->
  (NoLifecycleBy 0 (r251NativeAfterParent side), NoLifecycleBy 3 (r250MovedSuffix side))
r251SharedExteriors False =
  (fst (r251ReadJust (r247InspectOutsideLifecycle r45NameEq 0 (r251NativeAfterParent False)) Refl),
   fst (r251ReadJust (r247InspectOutsideLifecycle r45NameEq 3 (r250MovedSuffix False)) Refl))
r251SharedExteriors True =
  (fst (r251ReadJust (r247InspectOutsideLifecycle r45NameEq 0 (r251NativeAfterParent True)) Refl),
   fst (r251ReadJust (r247InspectOutsideLifecycle r45NameEq 3 (r250MovedSuffix True)) Refl))
