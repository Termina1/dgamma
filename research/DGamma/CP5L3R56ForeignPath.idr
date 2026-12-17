module DGamma.CP5L3R56ForeignPath

import DGamma.Calculus
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Defined moves of actual foreign Eq. 54 generators on one full original
||| tape. Bridges preserve all observed effects but need not equate states.
public export
data L3R56ForeignPath :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (actor : name) ->
  {first, last : SystemState name key value world error} ->
  Transitions first last -> EffectState name key value world -> EffectState name key value world -> Type where
  L3R56Stay :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {keyEq : DecEq key} -> {actor : name} ->
    {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
    {hereState : EffectState name key value world} ->
    L3R56ForeignPath keyEq actor whole hereState hereState
  L3R56Bridge :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {keyEq : DecEq key} -> {actor : name} ->
    {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
    {source, middle, target : EffectState name key value world} ->
    (0 related : EffectStateRelated keyEq source middle) ->
    L3R56ForeignPath keyEq actor whole middle target ->
    L3R56ForeignPath keyEq actor whole source target
  L3R56Actual :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {keyEq : DecEq key} -> {actor : name} ->
    {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
    {source, middle, target : EffectState name key value world} ->
    (before, afterState : SystemState name key value world error) ->
    (edgeNameEq : DecEq name) -> (edgeKeyEq : DecEq key) ->
    (action : Action name key value world error) -> (tag : RuleTag) ->
    (0 checked : checkedApplyAction @{edgeNameEq} @{edgeKeyEq} action before = Just (tag, afterState)) ->
    (0 occurs : OccursIn (Fired {before} {afterState} edgeNameEq edgeKeyEq action tag checked) whole) ->
    (0 foreignActor : Not (actor = actionOwner action)) ->
    (0 runs : partialEffectMapFor edgeNameEq edgeKeyEq action tag before source = Just middle) ->
    L3R56ForeignPath keyEq actor whole middle target ->
    L3R56ForeignPath keyEq actor whole source target
