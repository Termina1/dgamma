module DGamma.L2R60ParentStemMaps

import Data.List
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R60OwnerEffectShape
import DGamma.L2R60NativeMapSpine
import DGamma.L2R60ParentAdvanceMaps

%default total
%unbound_implicits off

||| Classify each native stem edge, in its actual physical order, including
||| all three parent callbacks, four inserts and two sibling retirements.
export
0 siblingStemMaps : NativeMapSpine siblingPrefix
siblingStemMaps = case parentAdvanceMaps of
  (first, second, last) =>
    NativeMapNext (OverwritesEffect emptyContext (\_ => Refl))
      (NativeMapNext (KeepsEffect (\_ => Refl))
        (NativeMapNext (OverwritesEffect emptyContext (\_ => Refl))
          (NativeMapNext first
            (NativeMapNext (OverwritesEffect emptyContext (\_ => Refl))
              (NativeMapNext second
                (NativeMapNext (OverwritesEffect emptyContext (\_ => Refl))
                  (NativeMapNext last
                    (NativeMapNext (KeepsEffect (\_ => Refl))
                      (NativeMapNext (KeepsEffect (\_ => Refl)) NativeMapEnd)))))))))
