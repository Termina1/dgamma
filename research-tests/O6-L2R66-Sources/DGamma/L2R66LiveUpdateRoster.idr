module DGamma.L2R66LiveUpdateRoster

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66RosterReplaceRead
import DGamma.L2R66DeletedNameAbsent

%default total
%unbound_implicits off

||| A native local update at a name observed on both sides must be the
||| replacement case. Only the observations on those two registries agree.
export
0 liveUpdateRoster : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (before, after : Registry name key value world error) ->
  RegistryLocalUpdate name key world error value ne actor before after ->
  (old, next : Fiber name key value world error) ->
  (0 beforeFound : lookupFiber {name} {key} {world} {error} {value} @{ne} actor before = Just old) ->
  (0 afterFound : lookupFiber {name} {key} {world} {error} {value} @{ne} actor after = Just next) ->
  declarationRoster {name} {key} {world} {error} {value} (bindings after) =
  declarationRoster {name} {key} {world} {error} {value} (bindings before)
liveUpdateRoster ne actor before _ (LocalInsert cell absent) old next beforeFound afterFound =
  void (nothingIsNotJust (trans (sym absent) beforeFound))
liveUpdateRoster ne actor before _ LocalDelete old next beforeFound afterFound =
  void (nothingIsNotJust (trans (sym (deletedNameAbsent ne actor before)) afterFound))
liveUpdateRoster ne actor (MkCoeffectContext entries unique) _
  (LocalReplace cell {oldFiber} {oldFound} {staticComponent}) old next beforeFound afterFound =
    rosterReplaceRead ne actor oldFiber cell entries oldFound staticComponent
