module DGamma.R251MovedTiling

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
import DGamma.R251SerialTiling
import DGamma.R251FinishEpisode
import DGamma.R251ReadJust
import DGamma.R251RootLeading
import DGamma.R251ParentEpisode
import DGamma.R251ChildEpisode
import DGamma.R251AfterParent
import DGamma.R251AfterChild
import DGamma.R251FirstMovedEpisode
import DGamma.R251LastMovedEpisode
import DGamma.R251LastRootLeading
import DGamma.R251LastRootTrace
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Two native successor chains, at the exact original right/left suffix
||| indices. Both moved roots have an empty intervening gap; no returned
||| operational trace is mentioned here.
public export
0 r251MovedTiling : (side : Bool) ->
  R251SerialTiling r45NameEq r45KeyEq (if side then [2,1] else [1,2]) r251AfterChild (r250MovedSuffix side)
r251MovedTiling False = R251SerialNext r251AfterChild (r251FirstMovedEpisode False) NoTransitions (r251LastRootTrace False)
  (fst (r251ReadJust (r247InspectOutsideLifecycle r45NameEq 1 r251AfterChild) Refl))
  (fst (r251ReadJust (r247InspectOutsideLifecycle r45NameEq 1 (r251LastRootTrace False)) Refl)) Refl
  (R251SerialNext (r251LastRootLeading False) (r251LastMovedEpisode False) NoTransitions NoTransitions
    (fst (r251ReadJust (r247InspectOutsideLifecycle r45NameEq 2 (r251LastRootLeading False)) Refl))
    NoLifecycleByEnd Refl R251SerialEnd)
r251MovedTiling True = R251SerialNext r251AfterChild (r251FirstMovedEpisode True) NoTransitions (r251LastRootTrace True)
  (fst (r251ReadJust (r247InspectOutsideLifecycle r45NameEq 2 r251AfterChild) Refl))
  (fst (r251ReadJust (r247InspectOutsideLifecycle r45NameEq 2 (r251LastRootTrace True)) Refl)) Refl
  (R251SerialNext (r251LastRootLeading True) (r251LastMovedEpisode True) NoTransitions NoTransitions
    (fst (r251ReadJust (r247InspectOutsideLifecycle r45NameEq 1 (r251LastRootLeading True)) Refl))
    NoLifecycleByEnd Refl R251SerialEnd)
