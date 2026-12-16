module DGamma.L2R90ChildRootCommitted

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R90ChildRootFrame
import DGamma.L2R90ChildRootLookup

%default total
%unbound_implicits off

||| Native committed reads under the two-head frame: foreign lookups are
||| equal, and the moved name has no old row and only an empty new table.
export
0 childRootCommitted : (root : Nat) -> (0 notChild : Not (root = 5)) ->
  {comp : Component Bool (\_ => Unit) Unit String} -> {child : Fiber Nat Bool (\_ => Unit) Unit String} ->
  (old, current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 absent : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} root (registry old) = Nothing) ->
  (0 frame : ChildRootFrame root comp child old current) -> (deps : List Bool) -> (view : View Nat deps) ->
  resolveCommittedValues @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} deps view (registry current) =
  resolveCommittedValues @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} deps view (registry old)
childRootCommitted root notChild old current absent frame [] EmptyView = Refl
childRootCommitted root notChild {comp} {child}
    (MkSystemState ambient (MkCoeffectContext base baseUnique)) (MkSystemState reached (MkCoeffectContext rows rowsUnique))
    absent frame (wanted :: tail) (ProviderView provider rest) =
  observe (valueFromProvider @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} provider wanted baseCells) Refl
  where
    baseCells : Registry Nat Bool (\_ => Unit) Unit String
    baseCells = MkCoeffectContext base baseUnique

    currentCells : Registry Nat Bool (\_ => Unit) Unit String
    currentCells = MkCoeffectContext rows rowsUnique

    read : Nat -> List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String)) -> Maybe (Fiber Nat Bool (\_ => Unit) Unit String)
    read = lookupEntries @{fst fixtureDictionaries} {value = FiberAt Nat Bool (\_ => Unit) Unit String}

    0 rootLookup : read root rows = Just (freshFiber comp Root)
    rootLookup = trans (cong (read root) (cong snapshotBindings (reachedChildHead frame)))
      (skipChild (decEq @{fst fixtureDictionaries} root 5) Refl)
      where
        0 atRoot : (decision : Dec (root = root)) -> (0 seen : decEq @{fst fixtureDictionaries} root root = decision) ->
          read root (Bind root (freshFiber comp Root) :: childTail frame) = Just (freshFiber comp Root)
        atRoot (Yes Refl) seen = rewrite seen in Refl
        atRoot (No different) seen = absurd (different Refl)

        0 skipChild : (decision : Dec (root = 5)) -> (0 seen : decEq @{fst fixtureDictionaries} root 5 = decision) ->
          read root (Bind 5 child :: Bind root (freshFiber comp Root) :: childTail frame) = Just (freshFiber comp Root)
        skipChild (Yes same) seen = absurd (notChild same)
        skipChild (No _) seen = rewrite seen in atRoot (decEq @{fst fixtureDictionaries} root root) Refl

    valuesAt : Nat -> Registry Nat Bool (\_ => Unit) Unit String -> Maybe Unit
    valuesAt name = valueFromProvider @{fst fixtureDictionaries} @{snd fixtureDictionaries} name wanted

    0 compareProvider : (name : Nat) -> (decision : Dec (name = root)) -> valuesAt name currentCells = valuesAt name baseCells
    compareProvider name (Yes same) = replace {p = \n => valuesAt n currentCells = valuesAt n baseCells} (sym same)
      (rewrite rootLookup in rewrite absent in Refl)
    compareProvider name (No apart) = foreignRead
      (lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
        {value = \_ => Unit} name baseCells) Refl
      where
        0 foreignRead : (seen : Maybe (Fiber Nat Bool (\_ => Unit) Unit String)) ->
          (0 exact : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
            {value = \_ => Unit} name baseCells = seen) -> valuesAt name currentCells = valuesAt name baseCells
        foreignRead Nothing exact = rewrite trans (childRootLookup name root apart (MkSystemState ambient baseCells)
          (MkSystemState reached currentCells) frame) exact in rewrite exact in Refl
        foreignRead (Just fiber) exact = rewrite trans (childRootLookup name root apart (MkSystemState ambient baseCells)
          (MkSystemState reached currentCells) frame) exact in rewrite exact in Refl

    0 observe : (seen : Maybe Unit) -> (0 observed : valuesAt provider baseCells = seen) ->
      resolveCommittedValues @{fst fixtureDictionaries} @{snd fixtureDictionaries}
        {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} (wanted :: tail) (ProviderView provider rest) currentCells =
      resolveCommittedValues @{fst fixtureDictionaries} @{snd fixtureDictionaries}
        {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} (wanted :: tail) (ProviderView provider rest) baseCells
    observe Nothing observed = rewrite trans (compareProvider provider (decEq @{fst fixtureDictionaries} provider root)) observed in
      rewrite observed in Refl
    observe (Just found) observed = rewrite trans (compareProvider provider (decEq @{fst fixtureDictionaries} provider root)) observed in
      rewrite observed in cong (map (OneDepValue found))
        (childRootCommitted root notChild (MkSystemState ambient baseCells) (MkSystemState reached currentCells) absent frame tail rest)
