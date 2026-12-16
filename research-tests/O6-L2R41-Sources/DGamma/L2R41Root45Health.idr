module DGamma.L2R41Root45Health

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R38Root45Cells
import DGamma.L2R41RegistryHealth
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exact component, parent, retirement flag, table and active EmptyView
||| of any registry entry at an extended endpoint. The only possible
||| names are the four constructor indices.
public export
data Root45LiveCell : Nat -> Fiber Nat Bool (\key => Unit) Unit String -> Type where
  Host0 : Root45LiveCell 0 (siblingFrame 3)
  Child3 : Root45LiveCell 3 (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))
  Root4 : Root45LiveCell 4 (setFiberLifecycle (freshFiber (anchorComponent True) Root) (Active id EmptyView))
  Root5 : Root45LiveCell 5 (setFiberLifecycle (freshFiber (anchorComponent False) Root) (Active id EmptyView))

||| Invert an occupied baseline lookup after excluding 3, 4 and 5.
||| The two retired siblings were actually removed in siblingState 14.
export
0 baseOnlyHost : (n : Nat) -> (fiber : Fiber Nat Bool (\key => Unit) Unit String) ->
  (0 notThree : Not (n = 3)) -> (0 notFour : Not (n = 4)) -> (0 notFive : Not (n = 5)) ->
  (0 found : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    @{fst fixtureDictionaries} n (registry (siblingState 14)) = Just fiber) -> Root45LiveCell n fiber
baseOnlyHost 0 fiber _ _ _ found = replace {p = Root45LiveCell 0} (justInjective found) Host0
baseOnlyHost 1 _ _ _ _ Refl impossible
baseOnlyHost 2 _ _ _ _ Refl impossible
baseOnlyHost 3 _ apart _ _ _ = absurd (apart Refl)
baseOnlyHost 4 _ _ apart _ _ = absurd (apart Refl)
baseOnlyHost 5 _ _ _ apart _ = absurd (apart Refl)
baseOnlyHost (S (S (S (S (S (S n)))))) _ _ _ _ Refl impossible

||| Every actually found endpoint binding is classified, including the
||| outside-roster exclusion through the original siblingState14 lookup.
export
0 classifyRoot45Lookup : {0 end : SystemState Nat Bool (\key => Unit) Unit String} ->
  (0 cells : Root45Cells end) -> (n : Nat) -> (fiber : Fiber Nat Bool (\key => Unit) Unit String) ->
  (0 found : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    @{fst fixtureDictionaries} n (registry end) = Just fiber) -> Root45LiveCell n fiber
classifyRoot45Lookup cells n fiber found = case decEq @{fst fixtureDictionaries} n 3 of
  Yes Refl => replace {p = Root45LiveCell 3} (justInjective (trans (sym (activeChild3 cells)) found)) Child3
  No notThree => case decEq @{fst fixtureDictionaries} n 4 of
    Yes Refl => replace {p = Root45LiveCell 4} (justInjective (trans (sym (activeRoot4 cells)) found)) Root4
    No notFour => case decEq @{fst fixtureDictionaries} n 5 of
      Yes Refl => replace {p = Root45LiveCell 5} (justInjective (trans (sym (activeRoot5 cells)) found)) Root5
      No notFive => baseOnlyHost n fiber notThree notFour notFive
        (trans (sym (otherAfter45 cells n notThree notFour notFive)) found)

||| The predicates reduce for each exact active cell against ANY actual
||| registry: targetFiber skips no active cell, resolves the empty
||| dependency list, and targetMatches compares two EmptyViews.
export
0 liveCellChecks : (0 fibers : Registry Nat Bool (\key => Unit) Unit String) ->
  {0 n : Nat} -> {0 fiber : Fiber Nat Bool (\key => Unit) Unit String} ->
  (0 cell : Root45LiveCell n fiber) ->
  (quietFiber @{fst fixtureDictionaries} @{snd fixtureDictionaries} fiber fibers = True, fiberNotFailed fiber = True)
liveCellChecks _ Host0 = (Refl, Refl)
liveCellChecks _ Child3 = (Refl, Refl)
liveCellChecks _ Root4 = (Refl, Refl)
liveCellChecks _ Root5 = (Refl, Refl)

||| These folds range over all actual binding entries, not over a guessed
||| list order or only the positive roster observations.
export
0 root45RegistryChecks : (0 end : SystemState Nat Bool (\key => Unit) Unit String) ->
  (0 cells : Root45Cells end) ->
  (quiet @{fst fixtureDictionaries} @{snd fixtureDictionaries} end = True, noFailedFibers end = True)
root45RegistryChecks end cells = closeRegistryHealth (fst fixtureDictionaries) (snd fixtureDictionaries) end
  (\n, fiber, found => liveCellChecks (registry end) (classifyRoot45Lookup cells n fiber found))
