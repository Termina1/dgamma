module DGamma.CP5L3R27UseFiniteRowExclusion

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R18ClosingRow
import DGamma.CP5L3R25RejectClosingScope
import DGamma.CP5L3R27FiniteRowExclusion
import DGamma.CP5L3R27ObservedClosingAt
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Refute a compatible closing row with the specific checked evidence
||| stored for its entry. Literal lookup equality identifies its cell.
public export
0 l3r27UseFiniteRowExclusion :
  {name, key, world, error, observed : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {live : GenerationEnvironment name} ->
  {deleted : List (RegistrationGeneration name)} -> {finalState : SystemState name key value world error} ->
  {actor : name} -> {stamp : RegistrationGeneration name} ->
  {observe : Component key value world error -> observed} -> {wanted : observed} ->
  L3R27FiniteRowExclusion nameEq live deleted finalState (actor, stamp) observe wanted ->
  Not (L3R27ObservedClosingAt nameEq live deleted finalState actor observe wanted)
l3r27UseFiniteRowExclusion (Left (found, notDiscarded)) (row ** _) = l3r25RejectClosingScope found notDiscarded row
l3r27UseFiniteRowExclusion (Right (_ ** (found, Left root))) (row ** _) =
  rootIsNotChild (trans (sym root) (trans (cong fiberParent (justInjective (trans (sym found) (present row)))) (generated row)))
  where
    0 rootIsNotChild : {parent : name} -> Root = ChildOf parent -> Void
    rootIsNotChild Refl impossible
l3r27UseFiniteRowExclusion {observe} (Right (_ ** (found, Right different))) (row ** same) =
  different (trans (cong (\c => observe (fiberComponent c)) (justInjective (trans (sym found) (present row)))) same)
