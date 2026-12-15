module DGamma.CP5L3R27RejectMixedParents

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R27OrdinaryStaticFields

%default total
%unbound_implicits off

||| An ordinary control never pairs an actual Root with an actual ChildOf,
||| in either orientation of the supplied CP3 control relation.
public export
0 l3r27RejectMixedParents :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {raw : NameBijection name} -> {leftCell, rightCell : Fiber name key value world error} ->
  {parent : name} -> FiberRelatedBy raw leftCell rightCell ->
  Either (fiberParent leftCell = ChildOf parent, fiberParent rightCell = Root)
         (fiberParent leftCell = Root, fiberParent rightCell = ChildOf parent) -> Void
l3r27RejectMixedParents {raw} {leftCell} {rightCell} {parent} related mixed = case mixed of
  Left (child, root) => childRoot
    (replace {p = \rightParent => ParentRelatedBy raw (ChildOf parent) rightParent} root
      (replace {p = \leftParent => ParentRelatedBy raw leftParent (fiberParent rightCell)} child
        (snd (l3r27OrdinaryStaticFields related))))
  Right (root, child) => rootChild
    (replace {p = \rightParent => ParentRelatedBy raw Root rightParent} child
      (replace {p = \leftParent => ParentRelatedBy raw leftParent (fiberParent rightCell)} root
        (snd (l3r27OrdinaryStaticFields related))))
  where
    0 childRoot : ParentRelatedBy raw (ChildOf parent) Root -> Void
    childRoot RootsRelated impossible
    childRoot (ChildrenRelated _) impossible

    0 rootChild : ParentRelatedBy raw Root (ChildOf parent) -> Void
    rootChild RootsRelated impossible
    rootChild (ChildrenRelated _) impossible
