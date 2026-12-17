module DGamma.R250SourceYield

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
import DGamma.R250SourceChildBirth
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Validate the actual birth's owner, reloading iterator, program member,
||| rank and deterministic catalog lookup. This is not a fabricated yield.
public export
0 r250SourceYield : ParentRegistrationYield r45Protocol r45NameEq 0 r45Child
  (registrationBefore (fst r250SourceChildBirth))
r250SourceYield = replace {p = ParentRegistrationYield r45Protocol r45NameEq 0 r45Child}
  (sym (snd (snd r250SourceChildBirth)))
  (MkParentRegistrationYield r45ParentBegun Refl r45YieldingStep [] id EmptyView
    Refl Here 0 1 Refl Refl 0 Refl Refl)
