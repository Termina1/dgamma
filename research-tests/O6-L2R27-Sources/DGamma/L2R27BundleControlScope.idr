module DGamma.L2R27BundleControlScope

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R19IndexedCore
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| An actual earlier root birth within THIS native spine, not a rank or a
||| match by raw name in another block. This observation alone does not
||| identify the current generation when name reuse is permitted.
public export
record EarlierPhysicalBundleBirth {name, key, world, error : Type} {value : key -> Type}
  {first, last : SystemState name key value world error} (trace : Transitions first last)
  (root : name) (controlAt : Nat) where
  constructor MkEarlierPhysicalBundleBirth
  birthAt : Nat
  birthComponent : Component key value world error
  0 birthPrecedes : LT birthAt controlAt
  0 birthObserved : nativeActionAt birthAt trace = Just (OInsert root Root birthComponent)
