module DGamma.L2R63NoCompatibleCut

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R63FirstCompatibleCut

%default total
%unbound_implicits off

||| Failure of the executable selector rejects every candidate. This
||| characterizes the failure case without a fixture-specific bound.
export
0 noCompatibleCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (component : Component key value world error) ->
  {0 first, last : SystemState name key value world error} -> {0 tape : Transitions first last} ->
  (trail : AvailabilityTrace name key world error value tape) ->
  (0 failure : firstCompatibleCut ne ke component trail = Nothing) -> (slot : Nat) ->
  rootCutCompatible name key world error value ne ke component slot trail = False
noCompatibleCut {name} {key} {world} {error} {value} ne ke component (AvailabilityEnd state) failure Z =
  observe (rootDeclaredProvisionsFree name key world error value ke component state) Refl
  where
    0 observe : (seen : Bool) -> (0 read : rootDeclaredProvisionsFree name key world error value ke component state = seen) ->
      rootDeclaredProvisionsFree name key world error value ke component state = False
    observe False read = read
    observe True read = absurd (nothingIsNotJust (sym (trans (sym positive) failure)))
      where
        0 positive : firstCompatibleCut ne ke component (AvailabilityEnd state) = Just 0
        positive = rewrite read in Refl
noCompatibleCut ne ke component (AvailabilityEnd state) failure (S _) = Refl
noCompatibleCut {name} {key} {world} {error} {value} ne ke component
  trail@(AvailabilityStep state (Fired cn ck act tag checked) rest tail) failure slot =
  observe (rootCutCompatible name key world error value ne ke component 0 trail) Refl
    (\noTail, index => noCompatibleCut ne ke component tail noTail index)
  where
    0 observe : (seen : Bool) -> (0 read : rootCutCompatible name key world error value ne ke component 0 trail = seen) ->
      (0 recurse : (0 noTail : firstCompatibleCut ne ke component tail = Nothing) -> (index : Nat) ->
        rootCutCompatible name key world error value ne ke component index tail = False) ->
      rootCutCompatible name key world error value ne ke component slot trail = False
    observe True read recurse = absurd (nothingIsNotJust (sym (trans (sym positive) failure)))
      where
        0 positive : firstCompatibleCut ne ke component trail = Just 0
        positive = rewrite read in Refl
    observe False read recurse = into slot
      where
        0 skip : firstCompatibleCut ne ke component trail = map S (firstCompatibleCut ne ke component tail)
        skip = rewrite read in Refl

        0 rejectTail : (seen : Maybe Nat) -> (0 exact : firstCompatibleCut ne ke component tail = seen) ->
          firstCompatibleCut ne ke component tail = Nothing
        rejectTail Nothing exact = exact
        rejectTail (Just index) exact = absurd (nothingIsNotJust
          (sym (trans (sym (trans skip (cong (map S) exact))) failure)))

        0 into : (index : Nat) -> rootCutCompatible name key world error value ne ke component index trail = False
        into Z = read
        into (S index) = recurse (rejectTail (firstCompatibleCut ne ke component tail) Refl) index
