module DGamma.CP5L3R9RecoveryOrdinal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Native recovery at one physical index, including the rule tag for the
||| two outcome-sensitive L-Advance recovery forms.
public export
data L3R9RecoveryOrdinal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, finalState : SystemState name key value world error} ->
  (parent : name) -> Nat -> Transitions first finalState -> Type where
  L3R9RecoveryHere :
    {name, key, world, error : Type} -> {value : key -> Type} -> {parent : name} ->
    {first, middle, finalState : SystemState name key value world error} ->
    (step : Transition first middle) -> (rest : Transitions middle finalState) ->
    (0 recovers : ParentRecoveryStep parent step) ->
    L3R9RecoveryOrdinal parent Z (MoreTransitions step rest)
  L3R9RecoveryLater :
    {name, key, world, error : Type} -> {value : key -> Type} -> {parent : name} -> {ordinal : Nat} ->
    {first, middle, finalState : SystemState name key value world error} ->
    (step : Transition first middle) -> (rest : Transitions middle finalState) ->
    (0 recovery : L3R9RecoveryOrdinal parent ordinal rest) ->
    L3R9RecoveryOrdinal parent (S ordinal) (MoreTransitions step rest)
