module DGamma.CP5L3R53OwnTableObservation

import DGamma.Calculus
import DGamma.Coeffects
import Decidable.Equality

%default total
%unbound_implicits off

||| Local observation law for one selected callback. With the same
||| capability and restricted own input, two successful calls may read
||| different ambient states but must yield the same own table. No claim is
||| made about their world results, errors, or inverses.
public export
0 L3R53OwnTableObservation :
  {key, world, error : Type} -> {value : key -> Type} -> {deps : List key} -> {provision : CoeffectSpec key} ->
  DecEq key -> StepEffect key value world error deps provision -> Type
L3R53OwnTableObservation {key} {world} {value} {deps} {provision} keyEq step =
  (capability : DepValues key value deps) -> (ownInput : CoeffectContext key value) ->
  (ambientL, ambientR : world) -> (afterL, afterR : LocalState key value world provision) ->
  (undoL, undoR : LocalState key value world provision -> LocalState key value world provision) ->
  runStepEffect step capability (MkLocalState ambientL (restrictOwnedPreservingOrder @{keyEq} provision ownInput)) = Right (afterL, undoL) ->
  runStepEffect step capability (MkLocalState ambientR (restrictOwnedPreservingOrder @{keyEq} provision ownInput)) = Right (afterR, undoR) ->
  ownedValues (localTable afterL) = ownedValues (localTable afterR)
