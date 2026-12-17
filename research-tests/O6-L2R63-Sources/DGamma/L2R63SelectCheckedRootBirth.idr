module DGamma.L2R63SelectCheckedRootBirth

import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.L2R63NativePrefixAvailability
import DGamma.L2R63FirstCompatibleCut
import DGamma.L2R63CompatibleCutSound
import DGamma.L2R63NoCompatibleCut

%default total
%unbound_implicits off

||| On the prefix of ANY actually checked root insertion, the selector
||| returns its least available cut. Existence comes from the real birth
||| guard at the current cut. Moving to the earlier cut still requires
||| a separate native replay producer, including historical freshness.
export
0 selectCheckedRootBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (component : Component key value world error) ->
  {initial : SystemState name key value world error} -> (before, after : SystemState name key value world error) ->
  (past : Transitions initial before) ->
  (0 born : checkedApplyAction @{ne} @{ke} (OInsert root Root component) before = Just (OInsertTag, after)) ->
  (slot : Nat **
    (firstCompatibleCut ne ke component (nativePrefixAvailability past) = Just slot,
     rootCutCompatible name key world error value ne ke component slot (nativePrefixAvailability past) = True,
     (earlier : Nat) -> (0 strict : LT earlier slot) ->
       rootCutCompatible name key world error value ne ke component earlier (nativePrefixAvailability past) = False))
selectCheckedRootBirth {name} {key} {world} {error} {value} ne ke root component (MkSystemState ambient cells) after past born =
  case foreignInsertPlanView ne ke root Root component ambient cells OInsertTag after
    (checkedActionProjects ne ke (OInsert root Root component) (MkSystemState ambient cells) after OInsertTag born) of
    MkForeignInsertPlanView _ guards => observe guards (firstCompatibleCut ne ke component (nativePrefixAvailability past)) Refl
  where
    0 atEnd : {first, last : SystemState name key value world error} -> (history : Transitions first last) ->
      rootCutCompatible name key world error value ne ke component (transitionCount history) (nativePrefixAvailability history) =
      rootDeclaredProvisionsFree name key world error value ke component last
    atEnd NoTransitions = Refl
    atEnd (MoreTransitions (Fired cn ck a tag check) tail) = atEnd tail

    0 observe : (0 free : rootDeclaredProvisionsFree name key world error value ke component (MkSystemState ambient cells) = True) ->
      (seen : Maybe Nat) -> (0 actual : firstCompatibleCut ne ke component (nativePrefixAvailability past) = seen) ->
      (slot : Nat **
        (firstCompatibleCut ne ke component (nativePrefixAvailability past) = Just slot,
         rootCutCompatible name key world error value ne ke component slot (nativePrefixAvailability past) = True,
         (earlier : Nat) -> (0 strict : LT earlier slot) ->
           rootCutCompatible name key world error value ne ke component earlier (nativePrefixAvailability past) = False))
    observe free (Just slot) actual = case compatibleCutSound ne ke component (nativePrefixAvailability past) slot actual of
      (available, earlierFails) => (slot ** (actual, available, earlierFails))
    observe free Nothing actual = absurd (uninhabited (trans (sym (trans (atEnd past) free))
      (noCompatibleCut ne ke component (nativePrefixAvailability past) actual (transitionCount past))))
