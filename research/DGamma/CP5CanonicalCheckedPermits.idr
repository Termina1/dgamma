module DGamma.CP5CanonicalCheckedPermits

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

private
0 projectedChildPermits : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> (0 empty : bindings (registry initial) = []) ->
  (actions : List (Action name key value world error)) -> (entries : WordCatalogEntries protocol actions) ->
  projectedNativeCheck ne ke protocol initial empty actions entries = True -> WordAllChildPermits protocol actions entries
projectedChildPermits ne ke protocol initial empty actions entries accepted with (checkCanonicalWord ne ke initial actions)
  projectedChildPermits ne ke protocol initial empty actions entries Refl | Nothing impossible
  projectedChildPermits ne ke protocol initial empty actions entries accepted | Just run with (decEq (quiet @{ne} @{ke} (certifiedFinal (wordExecution run))) True)
    projectedChildPermits ne ke protocol initial empty actions entries Refl | Just run | No _ impossible
    projectedChildPermits ne ke protocol initial empty actions entries accepted | Just run | Yes _ with (decEq (noFailedFibers (certifiedFinal (wordExecution run))) True)
      projectedChildPermits ne ke protocol initial empty actions entries Refl | Just run | Yes _ | No _ impossible
      projectedChildPermits ne ke protocol initial empty actions entries accepted | Just run | Yes _ | Yes _ with (decEq (cursorWordSafe (wordEvidence run)) True)
        projectedChildPermits ne ke protocol initial empty actions entries Refl | Just run | Yes _ | Yes _ | No _ impossible
        projectedChildPermits ne ke protocol initial empty actions entries accepted | Just run | Yes _ | Yes _ | Yes _ =
          checkWordDisciplineChildPermits protocol (wordEvidence run) empty entries accepted

export
0 licensedOccurrencePermit : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> (0 empty : bindings (registry initial) = []) ->
  (edge : Nat -> Nat -> Bool) -> (label : Nat -> Action name key value world error) ->
  (permits : (id : Nat) -> ActionCatalogEntries protocol (label id)) -> (ids : List Nat) ->
  isJust (checkLicensedGuardCandidate ne ke protocol initial empty edge label permits ids) = True ->
  (id : Nat) -> Elem id ids -> NonemptyChildPermit protocol (label id) (permits id)
licensedOccurrencePermit {name} {key} {world} {error} {value} ne ke protocol initial empty edge label permits ids accepted = readEvery ids
  (projectedChildPermits ne ke protocol initial empty (map label ids) (readWordCatalog {protocol} label permits ids)
    (boolAndRight _ _ (trans (sym (licensedCheckProjects ne ke protocol initial empty edge label permits ids)) accepted)))
  where
    0 readEvery : (word : List Nat) -> WordAllChildPermits protocol (map label word) (readWordCatalog {protocol} label permits word) ->
      (id : Nat) -> Elem id word -> NonemptyChildPermit protocol (label id) (permits id)
    readEvery (id :: suffix) (first, rest) _ Here = first
    readEvery (_ :: suffix) (first, rest) id (There later) = readEvery suffix rest id later
