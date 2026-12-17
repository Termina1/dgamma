module DGamma.R290NativeRoleAt

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow
import DGamma.R279CoreOrchestrationCell
import DGamma.R279BundleOrchestrationCell
import DGamma.R287RoleControlAt

%default total
%unbound_implicits off

||| Read back the source row at the actual core/bundle occurrence.
||| The two births retain their distinct membership, parent and, for
||| the attached birth, the ordered-root history and forcing reason.
public export
data R290NativeRoleAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {begin, coreEnd, end, before, afterState : SystemState name key value world error} ->
  {core : Transitions begin coreEnd} -> {attached : Transitions coreEnd end} -> {edge : Transition before afterState} ->
  Either (OccursIn edge core, R279CoreOrchestrationCell nameEq keyEq owner edge)
    (OccursIn edge attached, R279BundleOrchestrationCell nameEq keyEq owner core edge) -> Type where
  R290CoreBirthAt :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {begin, coreEnd, end, before, afterState : SystemState name key value world error} ->
    {core : Transitions begin coreEnd} -> {attached : Transitions coreEnd end} -> {edge : Transition before afterState} ->
    (0 member : OccursIn edge core) -> (child : name) -> (component : Component key value world error) ->
    (0 row : R264RegistrationRow nameEq keyEq child (ChildOf owner) component edge) ->
    R290NativeRoleAt {attached} (Left (member, R279CoreChildBirth child component row))
  R290AttachedBirthAt :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {begin, coreEnd, end, before, afterState : SystemState name key value world error} ->
    {core : Transitions begin coreEnd} -> {attached : Transitions coreEnd end} -> {edge : Transition before afterState} ->
    (0 member : OccursIn edge attached) -> (prior : List name) -> (root : name) ->
    (component : Component key value world error) ->
    (0 row : R264RegistrationRow nameEq keyEq root Root component edge) ->
    (0 reason : AttachedReason nameEq owner core prior component) ->
    R290NativeRoleAt {core} (Right (member, R279BundleRootBirth prior root component row reason))
  R290ControlAt :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {begin, coreEnd, end, before, afterState : SystemState name key value world error} ->
    {core : Transitions begin coreEnd} -> {attached : Transitions coreEnd end} -> {edge : Transition before afterState} ->
    {origin : Either (OccursIn edge core, R279CoreOrchestrationCell nameEq keyEq owner edge)
      (OccursIn edge attached, R279BundleOrchestrationCell nameEq keyEq owner core edge)} ->
    (controlled : name) -> {action : Action name key value world error} ->
    (expected : Parent name) -> (control : O19LocalControl controlled action) ->
    (0 row : R264ControlRow nameEq keyEq expected controlled control edge) ->
    (0 authentic : R287RoleControlAt origin expected control row) -> R290NativeRoleAt origin
