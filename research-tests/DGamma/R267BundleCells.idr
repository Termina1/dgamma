module DGamma.R267BundleCells

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264BundleReadback
import DGamma.R264ControlRow
import DGamma.R264LocatedHead
import DGamma.R264RegistrationRow
import DGamma.R267MappedCell
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| One image for each pointed cell of the original checked bundle, in
||| original traversal order. This does not claim that their images are
||| contiguous or that the returned tape has an attached bundle there.
public export
data R267BundleCells :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {prior : List name} -> {tape : Transitions start end} ->
  FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target ->
  Transitions initial start -> R264BundleReadback nameEq keyEq owner core prior tape -> Type where
  R267CellsEnd :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, sourceEnd, targetEnd, first, boundary, end : SystemState name key value world error} ->
    {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
    {owner : name} -> {core : Transitions first boundary} -> {prior : List name} ->
    {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
    {front : Transitions initial end} -> R267BundleCells chain front (R264BundleDone {owner} {core} {prior})
  R267CellsBirth :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, sourceEnd, targetEnd, first, boundary, start, next, end : SystemState name key value world error} ->
    {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
    {owner : name} -> {core : Transitions first boundary} -> {prior : List name} ->
    {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
    {front : Transitions initial start} -> {edge : Transition start next} -> {rest : Transitions next end} ->
    {root : name} -> {component : Component key value world error} ->
    {0 row : R264RegistrationRow nameEq keyEq root Root component edge} ->
    {0 reason : AttachedReason nameEq owner core prior component} ->
    {0 later : R264BundleReadback nameEq keyEq owner core (root :: prior) rest} ->
    R267MappedCell chain (transitionCount front) (r264LocatedHead edge rest (registrationRequest row)) ->
    R267BundleCells chain (appendTransitions front (MoreTransitions edge NoTransitions)) later ->
    R267BundleCells chain front (R264BundleBirth root component row reason later)
  R267CellsControl :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, sourceEnd, targetEnd, first, boundary, start, next, end : SystemState name key value world error} ->
    {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
    {owner : name} -> {core : Transitions first boundary} -> {prior : List name} ->
    {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
    {front : Transitions initial start} -> {edge : Transition start next} -> {rest : Transitions next end} ->
    {root : name} -> {action : Action name key value world error} -> {control : O19LocalControl root action} ->
    {0 member : Elem root prior} -> {0 row : R264ControlRow nameEq keyEq Root root control edge} ->
    {0 later : R264BundleReadback nameEq keyEq owner core prior rest} ->
    R267MappedCell chain (transitionCount front) (r264LocatedHead edge rest (controlRequest row)) ->
    R267BundleCells chain (appendTransitions front (MoreTransitions edge NoTransitions)) later ->
    R267BundleCells chain front (R264BundleControl root control member row later)
