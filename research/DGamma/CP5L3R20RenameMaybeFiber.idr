module DGamma.CP5L3R20RenameMaybeFiber

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R20RenameLifecycle

%default total
%unbound_implicits off

public export
0 l3r20RenameMaybeFiber : {name, key, world, error : Type} -> {value : key -> Type} ->
  {old, new : NameBijection name} ->
  (0 forward : (actor : name) -> renameForward old actor = renameForward new actor) ->
  {left, right : Maybe (Fiber name key value world error)} ->
  MaybeFiberRelatedBy old left right -> MaybeFiberRelatedBy new left right
l3r20RenameMaybeFiber _ RenamedAbsent = RenamedAbsent
l3r20RenameMaybeFiber {name} {old} {new} forward
  (RenamedPresent (RenamedFibers {component} parentL parentR retiredL retiredR tableL tableR
    lifeL lifeR parents retired lives)) =
  RenamedPresent (RenamedFibers {component} parentL parentR retiredL retiredR tableL tableR
    lifeL lifeR (rebuild parentL parentR parents) retired (l3r20RenameLifecycle forward lives))
  where
    0 rebuild : (left, right : Parent name) -> ParentRelatedBy old left right -> ParentRelatedBy new left right
    rebuild Root Root RootsRelated = RootsRelated
    rebuild (ChildOf parent) (ChildOf target) (ChildrenRelated oldImage) =
      ChildrenRelated (trans (sym (forward parent)) oldImage)
