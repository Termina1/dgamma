module DGamma.CP5L3R26ParentImageFromControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3

%default total
%unbound_implicits off

||| Read ParentRelatedBy from the actual control packet. Comparing its
||| indices with the actual ChildOf fields determines the forward parent
||| image; the backward coordinate follows from the chosen inverse law.
public export
0 l3r26ParentImageFromControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {raw : NameBijection name} -> {cellL, cellR : Fiber name key value world error} ->
  (parentL, parentR : name) ->
  fiberParent cellL = ChildOf parentL -> fiberParent cellR = ChildOf parentR ->
  FiberRelatedBy raw cellL cellR ->
  ( ParentRelatedBy raw (fiberParent cellL) (fiberParent cellR),
    renameForward raw parentL = parentR, renameBackward raw parentR = parentL )
l3r26ParentImageFromControl {name} {key} {world} {error} {value} {raw} {cellL} {cellR} parentL parentR ownsL ownsR bound =
  use (parents bound)
  where
    0 parents : {a, b : Fiber name key value world error} ->
      FiberRelatedBy raw a b -> ParentRelatedBy raw (fiberParent a) (fiberParent b)
    parents (RenamedFibers _ _ _ _ _ _ _ _ related _ _) = related

    0 image : ParentRelatedBy raw (ChildOf parentL) (ChildOf parentR) -> renameForward raw parentL = parentR
    image (ChildrenRelated exact) = exact

    0 use : ParentRelatedBy raw (fiberParent cellL) (fiberParent cellR) ->
      ( ParentRelatedBy raw (fiberParent cellL) (fiberParent cellR),
        renameForward raw parentL = parentR, renameBackward raw parentR = parentL )
    use related = keep related (image
      (replace {p = \rightParent => ParentRelatedBy raw (ChildOf parentL) rightParent} ownsR
        (replace {p = \leftParent => ParentRelatedBy raw leftParent (fiberParent cellR)} ownsL related)))
      where
        0 keep : ParentRelatedBy raw (fiberParent cellL) (fiberParent cellR) -> renameForward raw parentL = parentR ->
          ( ParentRelatedBy raw (fiberParent cellL) (fiberParent cellR),
            renameForward raw parentL = parentR, renameBackward raw parentR = parentL )
        keep relate exact = (relate, exact, trans (cong (renameBackward raw) (sym exact)) (renameLeftInverse raw parentL))
