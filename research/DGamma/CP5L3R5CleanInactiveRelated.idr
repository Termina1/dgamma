module DGamma.CP5L3R5CleanInactiveRelated

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3

%default total
%unbound_implicits off

||| Transport the clean-inactive endpoints only after their dependent
||| component indices agree. Owned tables are not part of this relation.
export
0 l3r5CleanInactiveRelated :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (renaming : NameBijection name) ->
  (left, right : Fiber name key value world error) ->
  (0 sameComponent : fiberComponent left = fiberComponent right) ->
  (0 parents : ParentRelatedBy renaming (fiberParent left) (fiberParent right)) ->
  (0 sameRetired : retired left = retired right) ->
  (0 leftClean : fiberLifecycle left = Inactive Nothing) ->
  (0 rightClean : fiberLifecycle right = Inactive Nothing) ->
  FiberRelatedBy renaming left right
l3r5CleanInactiveRelated {name} {key} {world} {error} {value} renaming
  (MkFiber leftComponent leftParent leftRetired leftTable leftPhase)
  (MkFiber rightComponent rightParent rightRetired rightTable rightPhase)
  sameComponent parents sameRetired leftClean rightClean =
    joinComponents leftComponent rightComponent sameComponent leftTable rightTable
      leftPhase rightPhase leftClean rightClean
  where
    0 joinComponents : (lhs, rhs : Component key value world error) -> (0 agrees : lhs = rhs) ->
      (lhsTable : OwnedTable key value (componentProvisions lhs)) ->
      (rhsTable : OwnedTable key value (componentProvisions rhs)) ->
      (lhsPhase : Lifecycle key value world error name (dependencies (componentDependencies lhs))
        (componentProvisions lhs)) ->
      (rhsPhase : Lifecycle key value world error name (dependencies (componentDependencies rhs))
        (componentProvisions rhs)) ->
      (0 lhsClean : lhsPhase = Inactive Nothing) -> (0 rhsClean : rhsPhase = Inactive Nothing) ->
      FiberRelatedBy renaming
        (MkFiber lhs leftParent leftRetired lhsTable lhsPhase)
        (MkFiber rhs rightParent rightRetired rhsTable rhsPhase)
    joinComponents component _ Refl lhsTable rhsTable _ _ Refl Refl =
      RenamedFibers leftParent rightParent leftRetired rightRetired lhsTable rhsTable
        (Inactive Nothing) (Inactive Nothing) parents sameRetired (RenamedInactive Refl)
