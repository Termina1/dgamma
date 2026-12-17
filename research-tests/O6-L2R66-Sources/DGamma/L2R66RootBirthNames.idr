module DGamma.L2R66RootBirthNames

import Data.List
import DGamma.Coeffects
import DGamma.Calculus

%default total
%unbound_implicits off

||| All physical root birth names, preserving order and multiplicity.
||| This observation deliberately excludes child births and controls.
public export
rootBirthNames : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, last : SystemState name key value world error} -> Transitions first last -> List name
rootBirthNames NoTransitions = []
rootBirthNames (MoreTransitions (Fired _ _ (OInsert actor Root _) _ _) rest) = actor :: rootBirthNames rest
rootBirthNames (MoreTransitions _ rest) = rootBirthNames rest
