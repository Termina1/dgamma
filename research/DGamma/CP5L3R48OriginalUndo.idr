module DGamma.CP5L3R48OriginalUndo

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48UndoSpine
import Decidable.Equality

%default total
%unbound_implicits off

||| One original Active row's surviving activation, from its real checked
||| Begin, seeded by the literal program and identity, to its exact stored
||| inverse. The scanner belongs to this tape alone.
public export
record L3R48OriginalUndo
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key) (actor : name)
  {initial, finalState : SystemState name key value world error}
  (tape : Transitions initial finalState)
  (component : Component key value world error) (parent : Parent name) (bit : Bool)
  (endTable : OwnedTable key value (componentProvisions component))
  (endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component))
  (view : View name (dependencies (componentDependencies component))) where
  constructor MkL3R48OriginalUndo
  0 nativeOpening : LastOpeningResult name key world error value nameEq keyEq actor tape
  0 nativeSeedTable : OwnedTable key value (componentProvisions component)
  0 nativeOpeningSource : lookupFiber @{nameEq} actor (registry (openingPreStart nativeOpening)) =
    Just (MkFiber component parent False nativeSeedTable (Inactive Nothing))
  0 nativeOpeningTarget : targetFiber @{nameEq} @{keyEq}
    (MkFiber component parent False nativeSeedTable (Inactive Nothing)) (registry (openingPreStart nativeOpening)) = Just view
  0 nativeOpeningLookup : lookupFiber @{nameEq} actor (registry (openingStart nativeOpening)) =
    Just (MkFiber component parent False nativeSeedTable (Reloading (componentProgram component) id view))
  0 originalUndoSpine : L3R48UndoSpine nameEq keyEq actor component view (traceAfterLastOpening nativeOpening) (componentProgram component) id endUndo
  0 originalUndoLookup : lookupFiber @{nameEq} actor (registry finalState) = Just (MkFiber component parent bit endTable (Active endUndo view))
  0 originalScanEndSite : Nat
  0 originalScanEndLive : GenerationEnvironment name
  0 originalUndoGeneration : L3R48OpeningGeneration nameEq keyEq actor nativeOpening originalScanEndSite originalScanEndLive
  0 originalUndoStampRead : lookupCurrentGeneration @{nameEq} actor originalScanEndLive = Just (openingStamp originalUndoGeneration)
