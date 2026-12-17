module DGamma.R273UninstalledAt

import Decidable.Equality
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.R268NativeCut

%default total
%unbound_implicits off

||| False installedness at a measured dependent boundary of this body,
||| including its endpoint when all earlier boundaries were installed.
public export
record R273UninstalledAt
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (owner : name)
  {first, last : SystemState name key value world error} (trace : Transitions first last) where
  constructor MkR273UninstalledAt
  badOrdinal : Nat
  badCut : R268NativeCut trace badOrdinal
  0 notInstalled : installedAt @{nameEq} owner (cutState badCut) = False
