module DGamma.L2R86CommittedUnderOverlay

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R86RootOverlay

%default total
%unbound_implicits off

||| Carry the actual committed dependency values through an inactive Root
||| overlay. This only uses equality of ordered rows for reading each provider;
||| no registry or validity proof is compared with the virtual insertion.
export
0 committedUnderOverlay : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (inserted : Component key value world error) ->
  (before, current : SystemState name key value world error) ->
  (0 absent : lookupFiber @{ne} {name} {key} {world} {error} {value} root (registry before) = Nothing) ->
  (0 overlay : runtimeSnapshot current = rootOverlay root inserted (runtimeSnapshot before)) ->
  (deps : List key) -> (view : View name deps) ->
  resolveCommittedValues @{ne} @{ke} {name} {key} {world} {error} {value} deps view (registry current) =
  resolveCommittedValues @{ne} @{ke} {name} {key} {world} {error} {value} deps view (registry before)
committedUnderOverlay ne ke root inserted before current absent overlay [] EmptyView = Refl
committedUnderOverlay {name} {key} {world} {error} {value} ne ke root inserted
    (MkSystemState ambient (MkCoeffectContext base baseUnique)) (MkSystemState reached (MkCoeffectContext rows rowsUnique))
    absent overlay (wanted :: tail) (ProviderView provider rest) =
  observe (valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value} provider wanted baseCells) Refl
  where
    baseCells : Registry name key value world error
    baseCells = MkCoeffectContext base baseUnique

    currentCells : Registry name key value world error
    currentCells = MkCoeffectContext rows rowsUnique

    virtualCells : Registry name key value world error
    virtualCells = insertBinding @{ne} root (freshFiber inserted Root) baseCells absent

    0 lookupFrame : lookupFiber @{ne} {name} {key} {world} {error} {value} provider currentCells =
      lookupFiber @{ne} {name} {key} {world} {error} {value} provider virtualCells
    lookupFrame = cong (lookupEntries @{ne} {value = FiberAt name key value world error} provider) (cong snapshotBindings overlay)

    0 valueAtSameRow : (seen : Maybe (Fiber name key value world error)) ->
      (0 read : lookupFiber @{ne} {name} {key} {world} {error} {value} provider virtualCells = seen) ->
      valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value} provider wanted currentCells =
      valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value} provider wanted virtualCells
    valueAtSameRow Nothing read = rewrite trans lookupFrame read in rewrite read in Refl
    valueAtSameRow (Just fiber) read = rewrite trans lookupFrame read in rewrite read in Refl

    0 valueFrame : valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value} provider wanted currentCells =
      valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value} provider wanted baseCells
    valueFrame = trans (valueAtSameRow (lookupFiber @{ne} provider virtualCells) Refl)
      (valueFromProviderInactiveInsert ne ke provider wanted root inserted Root baseCells absent)

    0 observe : (seen : Maybe (value wanted)) ->
      (0 read : valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value} provider wanted baseCells = seen) ->
      resolveCommittedValues @{ne} @{ke} {name} {key} {world} {error} {value} (wanted :: tail) (ProviderView provider rest) currentCells =
      resolveCommittedValues @{ne} @{ke} {name} {key} {world} {error} {value} (wanted :: tail) (ProviderView provider rest) baseCells
    observe Nothing read = rewrite trans valueFrame read in rewrite read in Refl
    observe (Just provided) read = rewrite trans valueFrame read in rewrite read in cong (map (OneDepValue provided))
      (committedUnderOverlay ne ke root inserted (MkSystemState ambient baseCells) (MkSystemState reached currentCells) absent overlay tail rest)
