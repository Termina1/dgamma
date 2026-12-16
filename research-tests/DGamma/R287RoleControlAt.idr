module DGamma.R287RoleControlAt

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R279CoreOrchestrationCell
import DGamma.R279BundleOrchestrationCell

%default total
%unbound_implicits off

||| Refine the exact observed R279 origin by its native control. The
||| expected parent and particular row are constructor indices, not
||| parameters a later reached check may silently substitute.
public export
data R287RoleControlAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {begin, coreEnd, end, before, afterState : SystemState name key value world error} ->
  {core : Transitions begin coreEnd} -> {attached : Transitions coreEnd end} -> {edge : Transition before afterState} ->
  Either (OccursIn edge core, R279CoreOrchestrationCell nameEq keyEq owner edge)
    (OccursIn edge attached, R279BundleOrchestrationCell nameEq keyEq owner core edge) ->
  {controlled : name} -> {action : Action name key value world error} -> (expected : Parent name) ->
  (control : O19LocalControl controlled action) -> R264ControlRow nameEq keyEq expected controlled control edge -> Type where
  R287CoreControlAt :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, child : name} ->
    {begin, coreEnd, end, before, afterState : SystemState name key value world error} ->
    {core : Transitions begin coreEnd} -> {attached : Transitions coreEnd end} -> {edge : Transition before afterState} ->
    {action : Action name key value world error} -> (control : O19LocalControl child action) ->
    (0 member : OccursIn edge core) -> (0 row : R264ControlRow nameEq keyEq (ChildOf owner) child control edge) ->
    R287RoleControlAt {attached} (Left (member, R279CoreChildControl child control row)) (ChildOf owner) control row
  R287AttachedControlAt :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, controlled : name} ->
    {begin, coreEnd, end, before, afterState : SystemState name key value world error} ->
    {core : Transitions begin coreEnd} -> {attached : Transitions coreEnd end} -> {edge : Transition before afterState} ->
    {action : Action name key value world error} -> (control : O19LocalControl controlled action) ->
    (0 member : OccursIn edge attached) -> (prior : List name) -> (0 earlier : Elem controlled prior) ->
    (0 row : R264ControlRow nameEq keyEq Root controlled control edge) ->
    R287RoleControlAt {owner} {core} (Right (member, R279BundleRootControl prior controlled control earlier row)) Root control row
