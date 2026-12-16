module DGamma.CP5L3R11CrossedActualChild

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureEndpoints
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Recover the actual fiber at lookup 3 from its checked parent readback;
||| no guess about the fiber's independent fields is needed.
public export
0 l3r11CrossedActualChild : (side : Bool) ->
  (child : Fiber Nat Void (const Unit) Unit Void **
    (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
       @{the (DecEq Nat) %search} 3 (registry (DPair.fst (l3r7FixtureReach side))) = Just child,
     fiberParent child = ChildOf 1))
l3r11CrossedActualChild side = case l3r7FixtureEndpoints side of
  (_, _, _, _, parentRead, _, _, _) => observed
    (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      @{the (DecEq Nat) %search} 3 (registry (DPair.fst (l3r7FixtureReach side)))) Refl parentRead
  where
    0 observed : (row : Maybe (Fiber Nat Void (const Unit) Unit Void)) ->
      (0 found : lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} 3 (registry (DPair.fst (l3r7FixtureReach side))) = row) ->
      map (fiberParent {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}) row = Just (ChildOf 1) ->
      (child : Fiber Nat Void (const Unit) Unit Void **
        (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
           @{the (DecEq Nat) %search} 3 (registry (DPair.fst (l3r7FixtureReach side))) = Just child,
         fiberParent child = ChildOf 1))
    observed Nothing _ parentRead = case parentRead of Refl impossible
    observed (Just child) found parentRead = (child ** (found, justInjective parentRead))
