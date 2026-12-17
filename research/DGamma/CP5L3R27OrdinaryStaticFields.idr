module DGamma.CP5L3R27OrdinaryStaticFields

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3

%default total
%unbound_implicits off

||| Equality of the actual component programs and the literal parent
||| relation, not merely equality of tags or of summarized keys.
public export
0 l3r27OrdinaryStaticFields :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {raw : NameBijection name} -> {leftCell, rightCell : Fiber name key value world error} ->
  FiberRelatedBy raw leftCell rightCell ->
  (fiberComponent leftCell = fiberComponent rightCell,
   ParentRelatedBy raw (fiberParent leftCell) (fiberParent rightCell))
l3r27OrdinaryStaticFields (RenamedFibers _ _ _ _ _ _ _ _ parents _ _) = (Refl, parents)
