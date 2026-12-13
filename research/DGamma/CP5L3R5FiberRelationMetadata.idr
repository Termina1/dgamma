module DGamma.CP5L3R5FiberRelationMetadata

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3

%default total
%unbound_implicits off

||| Read necessary metadata from an actual CP3 ordinary fiber relation.
||| The relation has no constructor that silently changes a component.
export
0 l3r5FiberRelationMetadata :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {renaming : NameBijection name} ->
  {left, right : Fiber name key value world error} ->
  FiberRelatedBy renaming left right ->
  (fiberComponent left = fiberComponent right,
   ParentRelatedBy renaming (fiberParent left) (fiberParent right))
l3r5FiberRelationMetadata (RenamedFibers _ _ _ _ _ _ _ _ parents _ _) = (Refl, parents)
