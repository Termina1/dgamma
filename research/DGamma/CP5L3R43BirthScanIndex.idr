module DGamma.CP5L3R43BirthScanIndex

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22IndexPrefix
import DGamma.CP5L3R22ReadLivePrefix
import DGamma.CP5L3R43EqualScanCut
import Decidable.Equality

%default total
%unbound_implicits off

||| Identify the portable pre-birth scan's environment with the actual
||| classified scanner at that same original physical cut.
public export
0 l3r43BirthScanIndex :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, current, finalState : SystemState name key value world error} ->
  {tape : Transitions initial finalState} -> {rest : Transitions current finalState} ->
  {child, parent : name} -> {component : Component key value world error} ->
  {ordinal : Nat} -> {live : GenerationEnvironment name} -> {index : RegistrationIndexState name} ->
  (birth : LocatedGeneratedRegistration child parent component tape) ->
  GenerationTraceScan nameEq Z [] (beforeRegistration birth) ordinal live ->
  L3R22IndexPrefix nameEq tape rest (registrationOrdinal birth) index ->
  live = indexedLiveGenerations index
l3r43BirthScanIndex {rest} birth scan classified =
  case l3r22ReadLivePrefix classified of
    (prior ** (split, at, exactScan)) => l3r43EqualScanCut
      (MoreTransitions (registrationTransition birth) (afterRegistration birth)) rest
      (trans (registrationDecomposition birth) (sym split)) (sym at) scan exactScan
