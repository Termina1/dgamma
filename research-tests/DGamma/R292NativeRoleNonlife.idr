module DGamma.R292NativeRoleNonlife

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow
import DGamma.R279BodyOrchestrationAt
import DGamma.R279BundleOrchestrationCell
import DGamma.R279CoreOrchestrationCell
import DGamma.R287RoleControlAt
import DGamma.R290NativeRoleAt

%default total
%unbound_implicits off

||| Read original nonlife from the actual typed native row, not from
||| failure of a paper-activation or replay attempt.
public export
0 r292NativeRoleNonlife :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {begin, cut, end, before, afterState : SystemState name key value world error} ->
  {core : Transitions begin cut} -> {attached : Transitions cut end} -> {edge : Transition before afterState} ->
  {origin : Either (OccursIn edge core, R279CoreOrchestrationCell nameEq keyEq owner edge)
    (OccursIn edge attached, R279BundleOrchestrationCell nameEq keyEq owner core edge)} ->
  R290NativeRoleAt origin -> isLifecycleAction (transitionAction edge) = False
r292NativeRoleNonlife (R290CoreBirthAt _ _ _ row) = cong isLifecycleAction (registrationRequest row)
r292NativeRoleNonlife (R290AttachedBirthAt _ _ _ _ row _) = cong isLifecycleAction (registrationRequest row)
r292NativeRoleNonlife (R290ControlAt _ _ LocalRetire row _) = cong isLifecycleAction (controlRequest row)
r292NativeRoleNonlife (R290ControlAt _ _ LocalRemove row _) = cong isLifecycleAction (controlRequest row)
