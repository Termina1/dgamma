module DGamma.R285StoredOrdinal

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike

%default total
%unbound_implicits off

||| Read the ordinal of this physical hit's original occurrence through
||| precisely the finite derivation stored by its cursor.
public export
0 r285StoredOrdinal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  {action : Action name key value world error} ->
  LocatedActionOccurrence action (cursorTrace prior) -> Nat
r285StoredOrdinal prior hit = locatedActionOrdinal
  (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit)
