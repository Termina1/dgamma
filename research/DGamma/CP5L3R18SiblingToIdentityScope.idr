module DGamma.CP5L3R18SiblingToIdentityScope

import DGamma.CP3
import DGamma.CP5L3R7SiblingRenamings

%default total
%unbound_implicits off

||| Exhaust the whole raw domain, not only the present registry. Exactly
||| rows 1 and 2 require the exception; every other Nat keeps its input image.
public export
0 l3r18SiblingToIdentityScope :
  {leftRow, rightRow : Nat -> Type} ->
  leftRow 1 -> rightRow 1 -> leftRow 2 -> rightRow 2 ->
  ( ((actor : Nat) -> Either
      (renameForward identityNameBijection actor = renameForward (fst l3r7SiblingRenamings) actor)
      (leftRow actor, rightRow (renameForward identityNameBijection actor))),
    ((actor : Nat) -> Either
      (renameBackward identityNameBijection actor = renameBackward (fst l3r7SiblingRenamings) actor)
      (rightRow actor, leftRow (renameBackward identityNameBijection actor))) )
l3r18SiblingToIdentityScope {leftRow} {rightRow} leftOne rightOne leftTwo rightTwo = (fwd, bwd)
  where
    0 fwd : (actor : Nat) -> Either
      (renameForward identityNameBijection actor = renameForward (fst l3r7SiblingRenamings) actor)
      (leftRow actor, rightRow (renameForward identityNameBijection actor))
    fwd Z = Left Refl
    fwd (S Z) = Right (leftOne, rightOne)
    fwd (S (S Z)) = Right (leftTwo, rightTwo)
    fwd (S (S (S rest))) = Left Refl

    0 bwd : (actor : Nat) -> Either
      (renameBackward identityNameBijection actor = renameBackward (fst l3r7SiblingRenamings) actor)
      (rightRow actor, leftRow (renameBackward identityNameBijection actor))
    bwd Z = Left Refl
    bwd (S Z) = Right (rightOne, leftOne)
    bwd (S (S Z)) = Right (rightTwo, leftTwo)
    bwd (S (S (S rest))) = Left Refl
