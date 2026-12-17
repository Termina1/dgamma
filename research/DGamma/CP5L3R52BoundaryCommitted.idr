module DGamma.CP5L3R52BoundaryCommitted

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R51OffsetBoundary
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the literal committed row at the boundary, distinguishing the
||| opened seed from the output of the last native own yield.
public export
0 l3r52BoundaryCommitted :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last, cut : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  (body : L3R48OriginalUndo nameEq keyEq actor tape component parent bit table undo view) ->
  {prior : Transitions (openingStart (nativeOpening body)) cut} -> {offset : Nat} ->
  L3R51OffsetBoundary nameEq keyEq actor component view prior offset ->
  (actualParent : Parent name ** actualBit : Bool ** actualTable : OwnedTable key value (componentProvisions component) **
    actualLife : Lifecycle key value world error name (dependencies (componentDependencies component)) (componentProvisions component) **
    ( lookupFiber @{nameEq} actor (registry cut) = Just (MkFiber component actualParent actualBit actualTable actualLife),
      committed actualLife = Just view ))
l3r52BoundaryCommitted {component} {parent} {view} body (L3R51AtOpening _ _ _ _ _) =
  (parent ** False ** nativeSeedTable body ** Reloading (componentProgram component) id view ** (nativeOpeningLookup body, Refl))
l3r52BoundaryCommitted {keyEq} {component} {view} body
    (L3R51AfterYield _ _ _ _ _ {rest} {undo} _ native) =
  case nativeDestination native of
    Left (_, _, found) =>
      (nativeParent native ** nativeBit native ** localTable (stageAfter (nativeEvaluation native)) **
        Active (pushLocalUndo @{keyEq} (componentProvisions component) undo (stageInverse (nativeEvaluation native))) view ** (found, Refl))
    Right (_ ** _ ** (_, _, found)) =>
      (nativeParent native ** nativeBit native ** localTable (stageAfter (nativeEvaluation native)) **
        Reloading rest (pushLocalUndo @{keyEq} (componentProvisions component) undo (stageInverse (nativeEvaluation native))) view ** (found, Refl))
