module DGamma.CP5L3R70ClosingForestRefuted

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R70ClosingForest
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureKey
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

0 differentBooleans : False = True -> Void
differentBooleans Refl impossible

0 forestLeftChildful : (n : Nat) ->
  hasChild {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{forestNames} n (registry (forestFinal False)) = True ->
  {current : GenerationEnvironment Nat} -> {deleted : List (RegistrationGeneration Nat)} ->
  VestigialEndpointGeneration Nat Void Unit Void (const Unit) forestNames forestKeys
    current deleted n (forestFinal False) -> Void
forestLeftChildful n hasChildren vestige =
  differentBooleans (trans (sym (vestigialHasNoChild vestige)) hasChildren)

0 forestMustPair : {history : RegistrationGenerationBijection Nat} ->
  {tree : RegistrationCorrespondenceByGeneration forestNames history (forestTrace False) (forestTrace True)} ->
  {raw : NameBijection Nat} ->
  (result : SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
    forestNames forestKeys tree raw) ->
  (n : Nat) -> isJust (forestLookup False n) = True ->
  hasChild {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{forestNames} n (registry (forestFinal False)) = True ->
  MaybeFiberRelatedBy raw (forestLookup False n) (forestLookup True (renameForward raw n))
forestMustPair result n present child = case endpointFiberDisposition (controlsModuloVestigial result n) of
  Left exact => exact
  Right (Left (vestige, _)) => void (forestLeftChildful n child vestige)
  Right (Right (Left (absent, _))) => void
    (differentBooleans (trans (sym (cong isJust absent)) present))
  Right (Right (Right (vestige, _))) => void (forestLeftChildful n child vestige)

0 renamedForestParent : NameBijection Nat -> Parent Nat -> Parent Nat
renamedForestParent raw Root = Root
renamedForestParent raw (ChildOf n) = ChildOf (renameForward raw n)

0 relatedForestParent : (raw : NameBijection Nat) -> {left, right : Parent Nat} ->
  ParentRelatedBy raw left right -> right = renamedForestParent raw left
relatedForestParent raw RootsRelated = Refl
relatedForestParent raw (ChildrenRelated exact) = cong ChildOf (sym exact)

0 relatedForestShape : (raw : NameBijection Nat) ->
  {left, right : Maybe (Fiber Nat Void (const Unit) Unit Void)} ->
  MaybeFiberRelatedBy raw left right ->
  map (\fiber => (length (componentProgram (fiberComponent fiber)), fiberParent fiber)) right =
  map (\fiber => (length (componentProgram (fiberComponent fiber)), renamedForestParent raw (fiberParent fiber))) left
relatedForestShape raw RenamedAbsent = Refl
relatedForestShape raw (RenamedPresent (RenamedFibers {component} _ _ _ _ _ _ _ _ parent _ _)) =
  cong (\p => Just (length (componentProgram component), p)) (relatedForestParent raw parent)

0 middleShapeForcesParent : (peer, mappedParent : Nat) -> forestShape True peer = Just (1, ChildOf mappedParent) -> mappedParent = 1
middleShapeForcesParent Z _ seen = case trans (sym (forestRightShapes Z)) seen of Refl impossible
middleShapeForcesParent (S Z) _ seen = case trans (sym (forestRightShapes (S Z))) seen of Refl impossible
middleShapeForcesParent (S (S Z)) _ seen = case trans (sym (forestRightShapes (S (S Z)))) seen of Refl => Refl
middleShapeForcesParent (S (S (S Z))) _ seen = case trans (sym (forestRightShapes (S (S (S Z))))) seen of Refl impossible
middleShapeForcesParent (S (S (S (S later)))) _ seen =
  case trans (sym (forestRightShapes (S (S (S (S later)))))) seen of Refl impossible

0 forestMiddlePair : {history : RegistrationGenerationBijection Nat} ->
  {tree : RegistrationCorrespondenceByGeneration forestNames history (forestTrace False) (forestTrace True)} ->
  (raw : NameBijection Nat) ->
  SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit) forestNames forestKeys tree raw ->
  MaybeFiberRelatedBy raw (forestLookup False 2) (forestLookup True (renameForward raw 2))
forestMiddlePair {history} {tree} raw result =
  forestMustPair {history} {tree} {raw} result 2 forestLeftMiddlePresent forestLeftMiddleChildful

0 forestMiddleParent : (raw : NameBijection Nat) ->
  MaybeFiberRelatedBy raw (forestLookup False 2) (forestLookup True (renameForward raw 2)) ->
  renameForward raw 0 = 1
forestMiddleParent raw exact = middleShapeForcesParent (renameForward raw 2) (renameForward raw 0)
  (relatedForestShape raw {left = forestLookup False 2} {right = forestLookup True (renameForward raw 2)} exact)

0 differentRootShapes : Just (the Nat 3, Root {name = Nat}) = Just (2, Root) -> Void
differentRootShapes Refl impossible

0 rightRootNotShort : forestShape True 1 = Just (2, Root) -> Void
rightRootNotShort seen = differentRootShapes (trans (sym (forestRightShapes 1)) seen)


0 forestRootExactShape : (raw : NameBijection Nat) ->
  MaybeFiberRelatedBy raw (forestLookup False 0) (forestLookup True (renameForward raw 0)) ->
  forestShape True (renameForward raw 0) = Just (2, Root)
forestRootExactShape raw exact =
  relatedForestShape raw {left = forestLookup False 0} {right = forestLookup True (renameForward raw 0)} exact

0 noAtForcedPosition : {a : Type} -> (observe : Nat -> a) -> (n, m : Nat) -> (expected : a) ->
  n = m -> (observe m = expected -> Void) -> observe n = expected -> Void
noAtForcedPosition observe n n expected Refl rejected found = rejected found

0 forestRootMismatch : (raw : NameBijection Nat) -> renameForward raw 0 = 1 ->
  MaybeFiberRelatedBy raw (forestLookup False 0) (forestLookup True (renameForward raw 0)) -> Void
forestRootMismatch raw forced exact = noAtForcedPosition (forestShape True) (renameForward raw 0) 1
  (Just (2, Root)) forced rightRootNotShort (forestRootExactShape raw exact)

||| The intermediate's only matching component forces 0 ↦ 1, but those
||| roots have different programs. Even maps that move external names fail.
export
0 forestRejectEveryMap : {history : RegistrationGenerationBijection Nat} ->
  (tree : RegistrationCorrespondenceByGeneration forestNames history (forestTrace False) (forestTrace True)) ->
  (raw : NameBijection Nat) ->
  SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
    forestNames forestKeys tree raw -> Void
forestRejectEveryMap {history} tree raw result = forestRootMismatch raw
  (forestMiddleParent raw (forestMiddlePair {history} {tree} raw result))
  (forestMustPair {history} {tree} {raw} result 0 forestLeftRootPresent forestLeftRootChildful)
