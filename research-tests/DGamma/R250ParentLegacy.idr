module DGamma.R250ParentLegacy

import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250SourceTrace
import DGamma.R250SourceWindows
import Data.Fin
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The unswapped parent is admitted by the old restricted grammar itself.
||| Its actual native child insertion is not erased to a lifecycle step.
public export
0 r250ParentLegacy : LegacyActorOnly 0 (blockBody (r250SourceWindows 0 Here))
r250ParentLegacy = LegacyActorYield _ _ Refl (LegacyActorStep _ _ Refl Refl LegacyActorEnd)
