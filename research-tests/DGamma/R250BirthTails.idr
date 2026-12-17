module DGamma.R250BirthTails

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250RightFirstCuts
import DGamma.R250MovedSuffix
import DGamma.R250PairedTape
import DGamma.R250PairedBirth
import DGamma.R250SourceTrace
import DGamma.R250SourceChildBirth
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Each actual tail after the child birth consists of lifecycle steps
||| alone. Neither contains its parent's Unload, so both events survive.
public export
0 r250BirthTails : (side : Bool) ->
  (LifecycleOnly (afterRegistration (fst (r250PairedBirth side))),
   NoParentUnload 0 (afterRegistration (fst (r250PairedBirth side))))
r250BirthTails side =
  (LifecycleOnlyStep _ _ Refl (LifecycleOnlyStep _ _ Refl (LifecycleOnlyStep _ _ Refl (life side))),
   NoParentUnloadStep _ _ (\same => case same of Refl impossible)
     (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
       (NoParentUnloadStep _ _ (\same => case same of Refl impossible) (unload side))))
  where
    0 life : (rightFirst : Bool) -> LifecycleOnly (r250MovedSuffix rightFirst)
    life False = LifecycleOnlyStep _ _ Refl (LifecycleOnlyStep _ _ Refl
      (LifecycleOnlyStep _ _ Refl (LifecycleOnlyStep _ _ Refl LifecycleOnlyEnd)))
    life True = LifecycleOnlyStep _ _ Refl (LifecycleOnlyStep _ _ Refl
      (LifecycleOnlyStep _ _ Refl (LifecycleOnlyStep _ _ Refl LifecycleOnlyEnd)))

    0 unload : (rightFirst : Bool) -> NoParentUnload 0 (r250MovedSuffix rightFirst)
    unload False = NoParentUnloadStep _ _ (\same => case same of Refl impossible)
      (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
        (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
          (NoParentUnloadStep _ _ (\same => case same of Refl impossible) NoParentUnloadEnd)))
    unload True = NoParentUnloadStep _ _ (\same => case same of Refl impossible)
      (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
        (NoParentUnloadStep _ _ (\same => case same of Refl impossible)
          (NoParentUnloadStep _ _ (\same => case same of Refl impossible) NoParentUnloadEnd)))
