module DGamma.CP5L3R33RetireBeforeBegin

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7FixtureKey
import DGamma.Metatheory
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| A successful Begin has a present source cell. On a well-formed source,
||| production retirement of that cell supplies another checked transition.
public export
0 l3r33RetireBeforeBegin :
  (source, afterBegin : SystemState Nat Void (const Unit) Unit Void) -> (tag : RuleTag) ->
  (0 begins : checkedApplyAction {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} @{the (DecEq Void) %search}
    (LBegin 2) source = Just (tag, afterBegin)) ->
  (0 valid : registryWellFormed {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} @{the (DecEq Void) %search} source = True) ->
  (after : SystemState Nat Void (const Unit) Unit Void **
    checkedApplyAction {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} @{the (DecEq Void) %search}
      (ORetire 2) source = Just (ORetireTag, after))
l3r33RetireBeforeBegin (MkSystemState ambient rows) afterBegin tag begins valid =
  observe (lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} 2 rows) Refl
  where
    0 observe : (observed : Maybe (Fiber Nat Void (const Unit) Unit Void)) ->
      (0 found : lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} 2 rows = observed) ->
      (after : SystemState Nat Void (const Unit) Unit Void **
        checkedApplyAction {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} @{the (DecEq Void) %search}
          (ORetire 2) (MkSystemState ambient rows) = Just (ORetireTag, after))
    observe Nothing found = void (nothingIsNotJust
      (trans (sym (rawMissing found)) (checkedActionProjects {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        (the (DecEq Nat) %search) (the (DecEq Void) %search) (LBegin 2)
        (MkSystemState ambient rows) afterBegin tag begins)))
      where
        0 rawMissing : lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} 2 rows = Nothing ->
          applyAction {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} @{the (DecEq Void) %search}
            (LBegin 2) (MkSystemState ambient rows) = Nothing
        rawMissing absent = rewrite absent in Refl
    observe (Just fiber) found =
      (MkSystemState ambient (replaceBinding @{the (DecEq Nat) %search} 2 (retireFiber fiber) rows) **
        rewrite found in
          rewrite registryWellFormedRetire {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} (the (DecEq Nat) %search) (the (DecEq Void) %search) ambient
            2 fiber rows found valid in Refl)
