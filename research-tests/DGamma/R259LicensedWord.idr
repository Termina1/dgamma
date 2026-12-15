module DGamma.R259LicensedWord

import DGamma.Calculus
import DGamma.CP3
import DGamma.R258RootCursor
import DGamma.R259HeadLicense
import DGamma.R259StepRefusal
import DGamma.R259StepCursor
import DGamma.R259StepAdvance
import DGamma.R259StepWhenLicensed
import Decidable.Equality

%default total
%unbound_implicits off

||| A finite sufficient condition, not a purported source-only frame law.
||| No tail license can be attached to a separately chosen next tape.
public export
data R259LicensedWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  List (Action name key value world error, RuleTag) ->
  R258RootCursor name key world error value protocol nameEq keyEq source root component origin position -> Type where
  R259LicensedNil : {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
    {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
    {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
    R259LicensedWord [] packet
  R259LicensedCons : {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
    {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
    {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
    {request : Action name key value world error} -> {tag : RuleTag} -> {rest : List (Action name key value world error, RuleTag)} ->
    (license : R259HeadLicense packet request tag) ->
    R259LicensedWord rest (nextRoot (DPair.fst (r259StepWhenLicensed license))) -> R259LicensedWord ((request, tag) :: rest) packet
