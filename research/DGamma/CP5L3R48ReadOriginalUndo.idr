module DGamma.CP5L3R48ReadOriginalUndo

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R11ScanNativeGenerations
import DGamma.CP5L3R48InstalledGenerationFold
import DGamma.CP5L3R48LastActiveOpening
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48OpeningSeed
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48ReadOpeningGeneration
import DGamma.CP5L3R48ReadUndoSpine
import DGamma.CP5L3R48UndoSpine
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the surviving spine on the original independently, from an
||| actual Active lookup. Unifying two hits of that same lookup identifies
||| the folded accumulator with the original stored closure literally.
public export
0 l3r48ReadOriginalUndo :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {initial, finalState : SystemState name key value world error} ->
  (tape : Transitions initial finalState) ->
  AlignedTransitions name key world error value nameEq keyEq tape -> bindings (registry initial) = [] ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  lookupFiber @{nameEq} actor (registry finalState) = Just (MkFiber component parent bit table (Active undo view)) ->
  L3R48OriginalUndo nameEq keyEq actor tape component parent bit table undo view
l3r48ReadOriginalUndo {name} {key} {world} {error} {value} nameEq keyEq actor tape aligned empty component parent bit table undo view found =
  fromOpening (l3r48LastActiveOpening nameEq keyEq actor tape aligned empty
    (MkFiber component parent bit table (Active undo view)) found Refl)
  where
    0 at : Fiber name key value world error -> Type
    at (MkFiber c p b t (Active u v)) = L3R48OriginalUndo nameEq keyEq actor tape c p b t u v
    at _ = Void
    0 assemble : (opening : LastOpeningResult name key world error value nameEq keyEq actor tape) ->
      (c : Component key value world error) -> (p : Parent name) ->
      (v : View name (dependencies (componentDependencies c))) ->
      (b : Bool) -> (t : OwnedTable key value (componentProvisions c)) ->
      (u : LocalState key value world (componentProvisions c) -> LocalState key value world (componentProvisions c)) ->
      (seed : OwnedTable key value (componentProvisions c)) ->
      lookupFiber @{nameEq} actor (registry (openingPreStart opening)) = Just (MkFiber c p False seed (Inactive Nothing)) ->
      targetFiber @{nameEq} @{keyEq} (MkFiber c p False seed (Inactive Nothing)) (registry (openingPreStart opening)) = Just v ->
      lookupFiber @{nameEq} actor (registry (openingStart opening)) =
        Just (MkFiber c p False seed (Reloading (componentProgram c) id v)) ->
      L3R48UndoSpine nameEq keyEq actor c v (traceAfterLastOpening opening) (componentProgram c) id u ->
      lookupFiber @{nameEq} actor (registry finalState) = Just (MkFiber c p b t (Active u v)) ->
      (site : Nat) -> (live : GenerationEnvironment name) ->
      L3R48OpeningGeneration nameEq keyEq actor opening site live ->
      L3R48OriginalUndo nameEq keyEq actor tape c p b t u v
    assemble opening c p v b t u seed source target opened spine endpoint site live stamp =
      MkL3R48OriginalUndo opening seed source target opened spine endpoint site live stamp
        (trans (l3r48InstalledGenerationFold (afterOpeningInstalled opening) (openingSuffixScan stamp)) (openingStampRead stamp))
    0 fromOpening : (opening : LastOpeningResult name key world error value nameEq keyEq actor tape) ->
      L3R48OriginalUndo nameEq keyEq actor tape component parent bit table undo view
    fromOpening opening =
      case l3r48OpeningSeed nameEq keyEq actor (openingPreStart opening) (openingStart opening) (lastOpeningStep opening) of
        (seedComponent ** seedParent ** seedTable ** seedView ** (source, target, opened)) =>
          case l3r48ReadUndoSpine nameEq keyEq actor (afterOpeningInstalled opening)
            seedComponent seedParent False seedTable id seedView (componentProgram seedComponent) opened
            (MkFiber component parent bit table (Active undo view)) found Refl of
            (storedUndo ** storedBit ** storedTable ** (spine, stored)) => case l3r11ScanNativeGenerations nameEq Z [] tape of
              (site ** live ** scan) => replace {p = at} (justInjective (trans (sym stored) found))
                (assemble opening seedComponent seedParent seedView storedBit storedTable storedUndo seedTable source target opened spine stored site live
                  (l3r48ReadOpeningGeneration opening empty aligned scan))
