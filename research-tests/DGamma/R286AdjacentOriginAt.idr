module DGamma.R286AdjacentOriginAt

import Control.Relation
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.R285StoredOrdinal
import DGamma.R286StoredSuffixFixed

%default total
%unbound_implicits off

||| The actual immediate right hit has its own current slot as original
||| ordinal, and therefore the exact initial-window offset demanded by the
||| pending coordinate. The proof does not inspect the right action label.
public export
0 r286AdjacentOriginAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, sourceLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (pending, expected : Nat) -> S pending = expected ->
  All (\site => LT site pending) (o19CrossingSites (cursorDerivation prior)) ->
  {action : Action name key value world error} ->
  (right : LocatedActionOccurrence action (cursorTrace prior)) ->
  locatedActionOrdinal right = S pending -> r285StoredOrdinal prior right = expected
r286AdjacentOriginAt prior pending expected physical old right adjacent =
  trans (r286StoredSuffixFixed prior pending old right
    (replace {p = LTE (S pending)} (sym adjacent) reflexive)) (trans adjacent physical)
