module DGamma.R262ReachRestrictedBlock

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.Metatheory
import DGamma.R258RootCursor
import DGamma.R259ActivationWord
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R262BodyInstalled
import DGamma.R262BuildRestrictedBlock
import DGamma.R262OpenedCore
import DGamma.R262ReachCheckedCore
import DGamma.R262ReachedRestriction
import DGamma.R262RestrictedObstruction
import DGamma.R262TargetCut
import Decidable.Equality

%default total
%unbound_implicits off

||| On a successful R261 run, always reconstruct the checked installed
||| activation. Independently decide if that precise window is a located
||| block; preserve the same unconsumed suffix in either branch.
public export
0 r262ReachRestrictedBlock : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {owner : name} -> {word : List (Action name key value world error, RuleTag)} ->
  (interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run) ->
  R259ActivationWord owner False ((LBegin owner, LBeginTag) :: word) ->
  R262ReachedRestriction owner interval
r262ReachRestrictedBlock {owner} nameEq keyEq interval grammar =
  case r262ReachCheckedCore nameEq keyEq interval grammar of
    (cut ** (opened, checkedRoot)) => MkR262ReachedRestriction {interval} cut opened
      (r262BodyInstalled nameEq keyEq owner (checkedBody opened)) checkedRoot
      (r262BuildRestrictedBlock nameEq keyEq owner cut opened)
