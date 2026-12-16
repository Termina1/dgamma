module DGamma.CP5L3R19ComposedPatchScope

import DGamma.CP3
import DGamma.CP5L3R19ClaimImage
import DGamma.CP5L3R19ClaimLookup
import DGamma.CP5L3R19ClosedClaims
import DGamma.CP5L3R19ComposeRight
import DGamma.CP5L3R19FindClaim
import DGamma.CP5L3R19RightPermutation
import Data.List.Elem
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift row evidence on every selected edge to both R18-shaped scopes
||| on the entire composed bijection. A hit can use the row branch even
||| if the selected edge keeps its old image; a miss always keeps it.
||| No endpoint equivalence is inferred from this evidence.
public export
0 l3r19ComposedPatchScope : (natEq : DecEq Nat) -> (old : NameBijection Nat) ->
  {protectLeft, protectRight : Nat -> Bool} -> {leftRow, rightRow : Nat -> Type} ->
  (batch : List (Nat, Nat)) -> (0 certified : L3R19ClosedClaims old protectLeft protectRight batch) ->
  (0 rows : All (\edge => (leftRow (fst edge), rightRow (snd edge))) batch) ->
  ( ((actor : Nat) -> Either
      (renameForward (l3r19ComposeRight old (l3r19RightPermutation natEq old batch certified)) actor = renameForward old actor)
      (leftRow actor, rightRow (renameForward (l3r19ComposeRight old (l3r19RightPermutation natEq old batch certified)) actor))),
    ((actor : Nat) -> Either
      (renameBackward (l3r19ComposeRight old (l3r19RightPermutation natEq old batch certified)) actor = renameBackward old actor)
      (rightRow actor, leftRow (renameBackward (l3r19ComposeRight old (l3r19RightPermutation natEq old batch certified)) actor))) )
l3r19ComposedPatchScope natEq old {leftRow} {rightRow} batch certified rows =
  ( \actor => forward actor (l3r19FindClaim natEq (\pair => renameForward old (fst pair)) batch (renameForward old actor)),
    \actor => backward actor (l3r19FindClaim natEq snd batch actor) )
  where
    0 forward : (actor : Nat) ->
      (seen : L3R19ClaimLookup (\pair => renameForward old (fst pair)) batch (renameForward old actor)) ->
      Either (l3r19ClaimImage snd (renameForward old actor) seen = renameForward old actor)
        (leftRow actor, rightRow (l3r19ClaimImage snd (renameForward old actor) seen))
    forward _ (L3R19ClaimMiss _) = Left Refl
    forward actor (L3R19ClaimHit edge at exact) = case indexAll at rows of
      (left, right) => Right (replace {p = leftRow} (trans (sym (renameLeftInverse old (fst edge)))
        (trans (cong (renameBackward old) exact) (renameLeftInverse old actor))) left, right)

    0 backward : (actor : Nat) -> (seen : L3R19ClaimLookup snd batch actor) ->
      Either (renameBackward old (l3r19ClaimImage (\pair => renameForward old (fst pair)) actor seen) = renameBackward old actor)
        (rightRow actor, leftRow (renameBackward old (l3r19ClaimImage (\pair => renameForward old (fst pair)) actor seen)))
    backward _ (L3R19ClaimMiss _) = Left Refl
    backward _ (L3R19ClaimHit edge at exact) = case indexAll at rows of
      (left, right) => Right (replace {p = rightRow} exact right,
        replace {p = leftRow} (sym (renameLeftInverse old (fst edge))) left)
