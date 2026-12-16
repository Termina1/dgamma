module DGamma.L2R63CompatibleCutSound

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R63FirstCompatibleCut

%default total
%unbound_implicits off

||| A returned ordinal is compatible on the exact native prefix, and
||| every strictly earlier ordinal fails. No premise asserts availability
||| at a hypothetical cut, and a position is not a replay certificate.
export
0 compatibleCutSound : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (component : Component key value world error) ->
  {0 first, last : SystemState name key value world error} -> {0 tape : Transitions first last} ->
  (trail : AvailabilityTrace name key world error value tape) -> (slot : Nat) ->
  (0 chose : firstCompatibleCut ne ke component trail = Just slot) ->
  (rootCutCompatible name key world error value ne ke component slot trail = True,
   (earlier : Nat) -> (0 strict : LT earlier slot) -> rootCutCompatible name key world error value ne ke component earlier trail = False)
compatibleCutSound {name} {key} {world} {error} {value} ne ke component trail@(AvailabilityEnd state) slot chose =
  observe (rootDeclaredProvisionsFree name key world error value ke component state) Refl
  where
    0 atZero : (n : Nat) -> (0 exact : n = 0) ->
      (0 good : rootDeclaredProvisionsFree name key world error value ke component state = True) ->
      (rootCutCompatible name key world error value ne ke component n trail = True,
       (earlier : Nat) -> (0 strict : LT earlier n) -> rootCutCompatible name key world error value ne ke component earlier trail = False)
    atZero _ Refl good = (good, \earlier, strict => absurd strict)

    0 observe : (seen : Bool) ->
      (0 checked : rootDeclaredProvisionsFree name key world error value ke component state = seen) ->
      (rootCutCompatible name key world error value ne ke component slot trail = True,
       (earlier : Nat) -> (0 strict : LT earlier slot) -> rootCutCompatible name key world error value ne ke component earlier trail = False)
    observe True checked = atZero slot (sym (justInjective (trans (sym (unfold True checked)) chose))) checked
      where
        0 unfold : (b : Bool) -> (0 exact : rootDeclaredProvisionsFree name key world error value ke component state = b) ->
          firstCompatibleCut ne ke component trail = (if b then Just 0 else Nothing)
        unfold b exact = rewrite exact in Refl
    observe False checked = absurd (nothingIsNotJust (trans (sym none) chose))
      where
        0 none : firstCompatibleCut ne ke component trail = Nothing
        none = rewrite checked in Refl
compatibleCutSound {name} {key} {world} {error} {value} ne ke component
  trail@(AvailabilityStep state (Fired myNe myKe action tag stepChecked) rest tail) slot chose =
  observe (rootCutCompatible name key world error value ne ke component 0 trail) Refl
    (\next, found => compatibleCutSound ne ke component tail next found)
  where
    0 earliest : (earlier, next : Nat) -> (0 strict : LT earlier (S next)) ->
      (0 bad : rootCutCompatible name key world error value ne ke component 0 trail = False) ->
      (0 prior : (i : Nat) -> (0 lt : LT i next) -> rootCutCompatible name key world error value ne ke component i tail = False) ->
      rootCutCompatible name key world error value ne ke component earlier trail = False
    earliest Z next strict bad prior = bad
    earliest (S earlier) next (LTESucc down) bad prior = prior earlier down

    0 atZero : (n : Nat) -> (0 exact : n = 0) ->
      (0 good : rootCutCompatible name key world error value ne ke component 0 trail = True) ->
      (rootCutCompatible name key world error value ne ke component n trail = True,
       (earlier : Nat) -> (0 strict : LT earlier n) -> rootCutCompatible name key world error value ne ke component earlier trail = False)
    atZero _ Refl good = (good, \earlier, strict => absurd strict)

    0 step : (n, next : Nat) -> (0 exact : n = S next) ->
      (0 bad : rootCutCompatible name key world error value ne ke component 0 trail = False) ->
      (rootCutCompatible name key world error value ne ke component next tail = True,
       (i : Nat) -> (0 strict : LT i next) -> rootCutCompatible name key world error value ne ke component i tail = False) ->
      (rootCutCompatible name key world error value ne ke component n trail = True,
       (earlier : Nat) -> (0 strict : LT earlier n) -> rootCutCompatible name key world error value ne ke component earlier trail = False)
    step _ next Refl bad (good, prior) = (good, \earlier, strict => earliest earlier next strict bad prior)

    0 observe : (seen : Bool) -> (0 checked : rootCutCompatible name key world error value ne ke component 0 trail = seen) ->
      (0 recurse : (slot' : Nat) -> (0 found : firstCompatibleCut ne ke component tail = Just slot') ->
        (rootCutCompatible name key world error value ne ke component slot' tail = True,
         (i : Nat) -> (0 strict : LT i slot') -> rootCutCompatible name key world error value ne ke component i tail = False)) ->
      (rootCutCompatible name key world error value ne ke component slot trail = True,
       (earlier : Nat) -> (0 strict : LT earlier slot) -> rootCutCompatible name key world error value ne ke component earlier trail = False)
    observe True checked recurse = atZero slot (sym (justInjective (trans (sym hit) chose))) checked
      where
        0 hit : firstCompatibleCut ne ke component trail = Just 0
        hit = rewrite checked in Refl
    observe False checked recurse = inspect (firstCompatibleCut ne ke component tail) Refl
      where
        0 skip : firstCompatibleCut ne ke component trail = map S (firstCompatibleCut ne ke component tail)
        skip = rewrite checked in Refl

        0 inspect : (seen : Maybe Nat) -> (0 exact : firstCompatibleCut ne ke component tail = seen) ->
          (rootCutCompatible name key world error value ne ke component slot trail = True,
           (earlier : Nat) -> (0 strict : LT earlier slot) -> rootCutCompatible name key world error value ne ke component earlier trail = False)
        inspect Nothing exact = absurd (nothingIsNotJust (trans (sym (trans skip (cong (map S) exact))) chose))
        inspect (Just next) exact = step slot next (sym (justInjective (trans (sym (trans skip (cong (map S) exact))) chose))) checked (recurse next exact)
