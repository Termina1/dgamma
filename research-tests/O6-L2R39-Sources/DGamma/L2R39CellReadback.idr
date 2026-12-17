module DGamma.L2R39CellReadback

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects

import DGamma.CP3
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| An observed Active lifecycle proves both executable state predicates
||| at its own registry key. A mere support-list position proves neither.
export
0 activeInstalledAtFromCell :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (who : name) ->
  (0 state : SystemState name key value world error) ->
  (0 cell : Fiber name key value world error) ->
  (0 found : lookupFiber @{ne} who (registry state) = Just cell) ->
  (0 active : isActive (fiberLifecycle cell) = True) ->
  (supportedActiveAt @{ne} who state = True, installedAt @{ne} who state = True)
activeInstalledAtFromCell ne who state cell found active =
  observe (Just cell) found (installedFromActive (fiberLifecycle cell) active, active)
  where
    0 observe : (0 visible : Maybe (Fiber name key value world error)) ->
      (0 lookupResult : lookupFiber @{ne} who (registry state) = visible) ->
      (0 bits : case visible of
        Nothing => Void
        Just actual => (installed (fiberLifecycle actual) = True, isActive (fiberLifecycle actual) = True)) ->
      (supportedActiveAt @{ne} who state = True, installedAt @{ne} who state = True)
    observe Nothing _ no = absurd no
    observe (Just _) lookupResult (installedNow, activeNow) =
      rewrite lookupResult in (activeNow, installedNow)
    0 installedFromActive : {0 deps : List key} -> {0 provision : CoeffectSpec key} ->
      (0 phase : Lifecycle key value world error name deps provision) ->
      isActive phase = True -> installed phase = True
    installedFromActive (Active _ _) eq = Refl
    installedFromActive (Inactive _) Refl impossible
    installedFromActive (Reloading _ _ _) eq = Refl
    installedFromActive (Unloading _ _ _) eq = Refl
