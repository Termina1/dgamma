module DGamma.L2R78OpenedBeginRow

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.CP4DeletionSelectedForeignLifecycleBegin

%default total
%unbound_implicits off

||| Read the actual replacement made by checked Begin. The returned actor
||| row is the Reloading row from this native Begin plan, not a phase guess.
export
0 openedBeginRow : (before, after : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 actual : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (LBegin 2) before = Just (LBeginTag, after)) ->
  (row : Fiber Nat Bool (\_ => Unit) Unit String ** lookupFiber @{fst fixtureDictionaries}
    {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 (registry after) = Just row)
openedBeginRow (MkSystemState ambient cells) after actual =
  observe (lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} 2 cells) Refl
  where
    0 raw : applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (LBegin 2) (MkSystemState ambient cells) = Just (LBeginTag, after)
    raw = checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LBegin 2) (MkSystemState ambient cells) after LBeginTag actual

    0 observe : (seen : Maybe (Fiber Nat Bool (\_ => Unit) Unit String)) ->
      (0 found : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
        {value = \_ => Unit} 2 cells = seen) ->
      (row : Fiber Nat Bool (\_ => Unit) Unit String ** lookupFiber @{fst fixtureDictionaries}
        {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 (registry after) = Just row)
    observe Nothing found = case trans (sym absent) raw of Refl impossible
      where
        0 absent : applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
          {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} (LBegin 2) (MkSystemState ambient cells) = Nothing
        absent = rewrite found in Refl
    observe (Just owner) found = case foreignBeginPlanView (fst fixtureDictionaries) (snd fixtureDictionaries)
      2 ambient cells owner found LBeginTag after raw of
      MkForeignBeginPlanView {component} {parent} {table} view _ _ _ exact =>
        reaches owner found (MkFiber component parent False table (Reloading (componentProgram component) id view)) exact
      where
        0 reaches : (old : Fiber Nat Bool (\_ => Unit) Unit String) ->
          (0 oldFound : lookupFiber @{fst fixtureDictionaries} 2 cells = Just old) ->
          (row : Fiber Nat Bool (\_ => Unit) Unit String) ->
          (0 exact : MkSystemState ambient (replaceBinding @{fst fixtureDictionaries} 2 row cells) = after) ->
          (opened : Fiber Nat Bool (\_ => Unit) Unit String ** lookupFiber @{fst fixtureDictionaries}
            {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 (registry after) = Just opened)
        reaches old oldFound row exact = (row ** replace
          {p = \state => lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
            {value = \_ => Unit} 2 (registry state) = Just row} exact
          (lookupReplacedFiber @{fst fixtureDictionaries} 2 old row cells oldFound))
