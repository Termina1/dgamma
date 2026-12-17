module DGamma.L2R70PresentInOriginalOrder

import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66RosterHasName
import DGamma.L2R66RosterNameRead
import DGamma.L2R70OriginalEndpointRows

%default total
%unbound_implicits off

||| Exhaust arbitrary physical lookups, including unsupported ones. The
||| order on the result is a reordering of the authenticated name roster.
export
0 presentInOriginalOrder : {state : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (rows : OriginalEndpointRows state) -> (n : Nat) -> (cell : Fiber Nat Bool (\_ => Unit) Unit String) ->
  (0 actual : lookupFiber @{fst fixtureDictionaries} n (registry state) = Just cell) -> Elem n [0,3,5,6,8]
presentInOriginalOrder {state} rows n cell actual = reorder [8,6,5,3,0] orderMap (decode [(8,[True]), (6,[]), (5,[False]), (3,[]), (0,[])]
  (trans (sym (cong (rosterHasName (fst fixtureDictionaries) n) (observedNames rows)))
    (trans (rosterNameRead (fst fixtureDictionaries) n (bindings (registry state)))
      (cong isJust (lookupFiberEntries (fst fixtureDictionaries) n cell (registry state) actual)))))
  where
    0 decode : (seen : List (Nat, List Bool)) ->
      (0 found : rosterHasName (fst fixtureDictionaries) n seen = True) -> Elem n (map fst seen)
    decode [] found = absurd found
    decode ((actor, keys) :: rest) found = inspect (decEq @{fst fixtureDictionaries} n actor) Refl
      where
        0 inspect : (answer : Dec (n = actor)) -> (0 read : decEq @{fst fixtureDictionaries} n actor = answer) ->
          Elem n (actor :: map fst rest)
        inspect (Yes same) _ = replace {p = \selected => Elem selected (actor :: map fst rest)} (sym same) Here
        inspect (No _) read = There (decode rest (trans (sym (rewrite read in Refl)) found))

    0 orderMap : All (\actor => Elem actor [0,3,5,6,8]) (the (List Nat) [8,6,5,3,0])
    orderMap = There (There (There (There Here))) :: There (There (There Here)) :: There (There Here) :: There Here :: Here :: []

    0 reorder : (seen : List Nat) -> (0 routes : All (\actor => Elem actor [0,3,5,6,8]) seen) ->
      (0 at : Elem n seen) -> Elem n [0,3,5,6,8]
    reorder [] [] at = absurd at
    reorder (_ :: _) (here :: _) Here = here
    reorder (_ :: rest) (_ :: later) (There at) = reorder rest later at
