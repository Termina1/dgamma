module DGamma.R251NativeTiling

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R247InspectOutsideLifecycle
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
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
import DGamma.R251NativeAfterParent
import DGamma.R251NativeAfterRoots
import DGamma.R251SharedExteriors
import DGamma.R251MovedTiling
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Shared parent and child tiles, then either exact native moved chain.
||| The prefix of each successor is constructed by appending its predecessor.
public export
0 r251NativeTiling : (side : Bool) ->
  R251SerialTiling r45NameEq r45KeyEq (0 :: 3 :: (if side then [2,1] else [1,2]))
    r251RootLeading (r251NativeAfterRoots side)
r251NativeTiling side = R251SerialNext r251RootLeading r251ParentEpisode NoTransitions (r251NativeAfterParent side)
  (fst (r251ReadJust (r247InspectOutsideLifecycle r45NameEq 0 r251RootLeading) Refl))
  (fst (r251SharedExteriors side)) Refl
  (R251SerialNext r251AfterParent r251ChildEpisode NoTransitions (r250MovedSuffix side)
    (fst (r251ReadJust (r247InspectOutsideLifecycle r45NameEq 3 r251AfterParent) Refl))
    (snd (r251SharedExteriors side)) Refl (r251MovedTiling side))
