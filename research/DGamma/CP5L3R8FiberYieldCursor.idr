module DGamma.CP5L3R8FiberYieldCursor

import DGamma.Calculus
import DGamma.Coeffects
import Data.List

%default total
%unbound_implicits off

||| The declared and pending tag words of the ACTUAL Reloading fiber. No
||| comparison of callbacks is needed to read the iterator cursor.
public export
l3r8FiberYieldCursor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  Fiber name key value world error -> Maybe (List (Maybe Nat), List (Maybe Nat))
l3r8FiberYieldCursor (MkFiber component _ _ _ (Reloading rest _ _)) =
  Just (map registrationYieldTag (componentProgram component), map registrationYieldTag rest)
l3r8FiberYieldCursor (MkFiber _ _ _ _ (Inactive _)) = Nothing
l3r8FiberYieldCursor (MkFiber _ _ _ _ (Active _ _)) = Nothing
l3r8FiberYieldCursor (MkFiber _ _ _ _ (Unloading _ _ _)) = Nothing
