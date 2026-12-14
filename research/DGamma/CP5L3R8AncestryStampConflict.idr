module DGamma.CP5L3R8AncestryStampConflict

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R8AncestryAgreement
import DGamma.CP5L3R8DiscardAncestry
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect every actual comparison. A negative result at any level refutes
||| agreement of the entire chain. Nothing means no stamp conflict was
||| found, NOT that any intermediate components have been paired.
export
0 l3r8AncestryStampConflict :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : Decidable.Equality.DecEq name} ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
  {mapping : RegistrationGenerationBijection name} -> {stampL, stampR : RegistrationGeneration name} ->
  (tree : L3R8DiscardAncestry name key world error value nameEq left right mapping stampL stampR) ->
  Maybe (Not (L3R8AncestryAgreement tree))
l3r8AncestryStampConflict (L3R8ReachedBirthComparison _ _ (Left conflict)) = Just (\(_, matched) => conflict matched)
l3r8AncestryStampConflict (L3R8ReachedBirthComparison _ _ (Right _)) = Nothing
l3r8AncestryStampConflict (L3R8DescendBothDiscards _ _ (No conflict) _) = Just (\(_, matched, _) => conflict matched)
l3r8AncestryStampConflict (L3R8DescendBothDiscards _ _ (Yes _) earlier) =
  case l3r8AncestryStampConflict earlier of
    Nothing => Nothing
    Just conflict => Just (\(_, _, prior) => conflict prior)
