module DGamma.L2R24Lifetime

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionSelectedOwn
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6ForcedScan
import DGamma.L2R22SelectedObservations
import DGamma.L2R23ChainWord
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Presence and immutable registration metadata; neither the owned table nor
||| the (possibly function-valued) run-time lifecycle is returned.
public export
declarationView : {name, key, world, error : Type} -> {value : key -> Type} ->
  Maybe (Fiber name key value world error) -> Maybe (Parent name, Component key value world error)
declarationView Nothing = Nothing
declarationView (Just fiber) = Just (fiberParent fiber, fiberComponent fiber)

public export
declarationAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> name -> SystemState name key value world error -> Maybe (Parent name, Component key value world error)
declarationAt {name} {key} {world} {error} {value} observer actor source =
  declarationView (lookupFiber {name} {key} {world} {error} {value} @{observer} actor (registry source))

||| The local update's static evidence, not the particular run-time values of
||| its fibers, preserves the observer's declaration. This covers any own
||| replacement (including lifecycle rules); insert/delete contradict presence
||| at one endpoint under the independently chosen lawful lookup dictionary.
export
0 localEditRetainsStatic : {name, key, world, error : Type} -> {value : key -> Type} ->
  (reader, writer : DecEq name) -> (actor : name) ->
  (source : Registry name key value world error) -> {target : Registry name key value world error} ->
  (update : RegistryLocalUpdate name key world error value writer actor source target) ->
  (0 beforePresent : Not (declarationView (lookupFiber {name} {key} {world} {error} {value} @{reader} actor source) = Nothing)) ->
  (0 afterPresent : Not (declarationView (lookupFiber {name} {key} {world} {error} {value} @{reader} actor target) = Nothing)) ->
  declarationView (lookupFiber {name} {key} {world} {error} {value} @{reader} actor target) =
  declarationView (lookupFiber {name} {key} {world} {error} {value} @{reader} actor source)
localEditRetainsStatic reader writer actor source (LocalInsert inserted absent) beforePresent afterPresent =
  void (beforePresent (cong declarationView (trans (lookupFiberDecEqCoherent reader writer actor source) absent)))
localEditRetainsStatic reader writer actor source (LocalReplace next {oldFiber} {oldFound} {staticComponent} {staticParent}) beforePresent afterPresent =
  trans (cong declarationView (trans (lookupFiberDecEqCoherent reader writer actor (replaceBinding @{writer} actor next source))
    (lookupReplacedFiber @{writer} actor oldFiber next source oldFound)))
    (trans (cong Just (cong2 (,) staticParent staticComponent))
      (cong declarationView (sym (trans (lookupFiberDecEqCoherent reader writer actor source) oldFound))))
localEditRetainsStatic reader writer actor source LocalDelete beforePresent afterPresent =
  void (afterPresent (cong declarationView
    (trans (lookupFiberDecEqCoherent reader writer actor (deleteBinding @{writer} actor source))
      (DGamma.CP4DeletionSelectedOwn.lookupDeleteSelf @{writer} actor source))))
