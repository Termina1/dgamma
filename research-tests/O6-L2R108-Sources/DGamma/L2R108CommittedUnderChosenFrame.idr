module DGamma.L2R108CommittedUnderChosenFrame

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R108ChosenChildFrame
import DGamma.L2R108LookupUnderChosenFrame

%default total
%unbound_implicits off

||| Native committed reads under the two-head frame: foreign lookups are
||| equal, and the moved name has no old row and only an empty new table.
||| The view reads with the genuine Finish decisions, not the scan decisions.
export
0 committedUnderNativeChildRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root, chosen : name) -> (0 notChild : Not (root = chosen)) ->
  {comp : Component key value world error} -> {child : Fiber name key value world error} ->
  (0 old, current : SystemState name key value world error) ->
  (0 absent : lookupFiber @{ne} {name} {key} {world} {error}
    {value} root (registry old) = Nothing) ->
  (0 frame : ChosenChildFrame chosen root comp child old current) -> (deps : List key) -> (view : View name deps) ->
  resolveCommittedValues @{ne} @{ke}
    {name} {key} {world} {error} {value} deps view (registry current) =
  resolveCommittedValues @{ne} @{ke}
    {name} {key} {world} {error} {value} deps view (registry old)
committedUnderNativeChildRoot ne ke root chosen notChild old current absent frame [] EmptyView = Refl
committedUnderNativeChildRoot {name} {key} {world} {error} {value} ne ke root chosen notChild {comp} {child}
    (MkSystemState ambient (MkCoeffectContext base baseUnique)) (MkSystemState reached (MkCoeffectContext rows rowsUnique))
    absent frame (wanted :: tail) (ProviderView provider rest) =
  observe (valueFromProvider @{ne} @{ke}
    {name} {key} {world} {error} {value} provider wanted baseCells) Refl
  where
    baseCells : Registry name key value world error
    baseCells = MkCoeffectContext base baseUnique

    currentCells : Registry name key value world error
    currentCells = MkCoeffectContext rows rowsUnique

    read : name -> List (Binding name (FiberAt name key value world error)) -> Maybe (Fiber name key value world error)
    read = lookupEntries @{ne} {value = FiberAt name key value world error}

    0 rootLookup : read root rows = Just (freshFiber comp Root)
    rootLookup = trans (cong (read root) (cong snapshotBindings (reachedChildHead frame)))
      (skipChild (decEq @{ne} root chosen) Refl)
      where
        0 atRoot : (decision : Dec (root = root)) -> (0 seen : decEq @{ne} root root = decision) ->
          read root (Bind root (freshFiber comp Root) :: childTail frame) = Just (freshFiber comp Root)
        atRoot (Yes Refl) seen = rewrite seen in Refl
        atRoot (No different) seen = absurd (different Refl)

        0 skipChild : (decision : Dec (root = chosen)) -> (0 seen : decEq @{ne} root chosen = decision) ->
          read root (Bind chosen child :: Bind root (freshFiber comp Root) :: childTail frame) = Just (freshFiber comp Root)
        skipChild (Yes same) seen = absurd (notChild same)
        skipChild (No _) seen = rewrite seen in atRoot (decEq @{ne} root root) Refl

    valuesAt : name -> Registry name key value world error -> Maybe (value wanted)
    valuesAt providerName = valueFromProvider @{ne} @{ke} providerName wanted

    0 compareProvider : (providerName : name) -> (decision : Dec (providerName = root)) -> valuesAt providerName currentCells = valuesAt providerName baseCells
    compareProvider providerName (Yes same) = replace {p = \n => valuesAt n currentCells = valuesAt n baseCells} (sym same)
      (rewrite rootLookup in rewrite absent in Refl)
    compareProvider providerName (No apart) = foreignRead
      (lookupFiber @{ne} {name} {key} {world} {error}
        {value} providerName baseCells) Refl
      where
        0 foreignRead : (seen : Maybe (Fiber name key value world error)) ->
          (0 exact : lookupFiber @{ne} {name} {key} {world} {error}
            {value} providerName baseCells = seen) -> valuesAt providerName currentCells = valuesAt providerName baseCells
        foreignRead Nothing exact = rewrite trans (lookupUnderNativeChildRoot ne providerName root chosen apart (MkSystemState ambient baseCells)
          (MkSystemState reached currentCells) frame) exact in rewrite exact in Refl
        foreignRead (Just fiber) exact = rewrite trans (lookupUnderNativeChildRoot ne providerName root chosen apart (MkSystemState ambient baseCells)
          (MkSystemState reached currentCells) frame) exact in rewrite exact in Refl

    0 observe : (seen : Maybe (value wanted)) -> (0 observed : valuesAt provider baseCells = seen) ->
      resolveCommittedValues @{ne} @{ke}
        {name} {key} {world} {error} {value} (wanted :: tail) (ProviderView provider rest) currentCells =
      resolveCommittedValues @{ne} @{ke}
        {name} {key} {world} {error} {value} (wanted :: tail) (ProviderView provider rest) baseCells
    observe Nothing observed = rewrite trans (compareProvider provider (decEq @{ne} provider root)) observed in
      rewrite observed in Refl
    observe (Just found) observed = rewrite trans (compareProvider provider (decEq @{ne} provider root)) observed in
      rewrite observed in cong (map (OneDepValue found))
        (committedUnderNativeChildRoot ne ke root chosen notChild (MkSystemState ambient baseCells) (MkSystemState reached currentCells) absent frame tail rest)
