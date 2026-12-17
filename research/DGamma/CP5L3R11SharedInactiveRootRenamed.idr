module DGamma.CP5L3R11SharedInactiveRootRenamed

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3

%default total
%unbound_implicits off

||| Two controls linked to the same inactive root are nominally related under
||| any name map: roots have no parent reference, and inactive controls have
||| no providers to rename. Dynamic tables remain a separate effect clause.
public export
0 l3r11SharedInactiveRootRenamed :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (mapping : NameBijection name) ->
  {component : Component key value world error} -> {flag : Bool} -> {outcome : Maybe error} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {left, right : Maybe (Fiber name key value world error)} ->
  FiberControlMaybeRelated (Just (MkFiber component Root flag table (Inactive outcome))) left ->
  FiberControlMaybeRelated (Just (MkFiber component Root flag table (Inactive outcome))) right ->
  MaybeFiberRelatedBy mapping left right
l3r11SharedInactiveRootRenamed {name} {key} {world} {error} {value} mapping
  (SomeControlFibers (FibersControlRelated _ leftParent _ leftFlag _ leftTable _ leftPhase
    leftRoot leftRetired leftControl))
  (SomeControlFibers (FibersControlRelated _ rightParent _ rightFlag _ rightTable _ rightPhase
    rightRoot rightRetired rightControl)) =
      RenamedPresent (RenamedFibers leftParent rightParent leftFlag rightFlag leftTable rightTable
        leftPhase rightPhase (roots leftRoot rightRoot)
        (trans (sym leftRetired) rightRetired) (phases leftControl rightControl))
  where
    0 roots : {p, q : Parent name} -> Root = p -> Root = q -> ParentRelatedBy mapping p q
    roots Refl Refl = RootsRelated

    0 phases : {deps : List key} -> {provision : CoeffectSpec key} -> {initialOutcome : Maybe error} ->
      {lhs, rhs : Lifecycle key value world error name deps provision} ->
      LifecycleControlRelated (Inactive initialOutcome) lhs -> LifecycleControlRelated (Inactive initialOutcome) rhs ->
      LifecycleRelatedBy mapping lhs rhs
    phases (InactiveControls x) (InactiveControls y) = RenamedInactive (trans (sym x) y)
