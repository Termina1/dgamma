module DGamma.CP5L3R46ParentAgreement

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| The parent checks in the two clauses agree. In the child case the
||| ParentRelatedBy image equation and the raw left inverse are both used.
public export
0 l3r46ParentAgreement :
  {name : Type} -> (renaming : NameBijection name) -> (candidate : name -> Bool) ->
  (left, right : Parent name) -> ParentRelatedBy renaming left right ->
  Equal {a = Bool} {b = Bool}
    (case left of Root => True; ChildOf parent => candidate parent)
    (case right of Root => True; ChildOf parent => candidate (renameBackward renaming parent))
l3r46ParentAgreement renaming candidate _ _ RootsRelated = Refl
l3r46ParentAgreement renaming candidate _ _ (ChildrenRelated {leftParent} image) =
  cong candidate (trans (sym (renameLeftInverse renaming leftParent)) (cong (renameBackward renaming) image))
