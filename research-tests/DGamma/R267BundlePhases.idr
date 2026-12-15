module DGamma.R267BundlePhases

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264BundleReadback
import DGamma.R264ControlRow
import DGamma.R264LocatedHead
import DGamma.R264RegistrationRow
import DGamma.R267BirthPhases
import DGamma.R267BundleCells
import DGamma.R267ControlPhases
import DGamma.R267MappedCell
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Native phase readback for every image, indexed by the exact cell walk
||| rather than by a list of raw root names or expected rule tags.
public export
data R267BundlePhases :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {prior : List name} -> {tape : Transitions start end} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {front : Transitions initial start} -> {0 readback : R264BundleReadback nameEq keyEq owner core prior tape} ->
  R267BundleCells chain front readback -> Type where
  R267PhasesEnd :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, sourceEnd, targetEnd, first, boundary, end : SystemState name key value world error} ->
    {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
    {owner : name} -> {core : Transitions first boundary} -> {prior : List name} ->
    {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
    {front : Transitions initial end} -> R267BundlePhases (R267CellsEnd {chain} {front} {owner} {core} {prior})
  R267PhasesBirth :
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
    {mapped : R267MappedCell chain (transitionCount front) (r264LocatedHead edge rest (registrationRequest row))} ->
    {tail : R267BundleCells chain (appendTransitions front (MoreTransitions edge NoTransitions)) later} ->
    (0 phase : R267BirthPhases chain (mappedHit mapped)) -> R267BundlePhases tail ->
    R267BundlePhases (R267CellsBirth {chain} {front} {edge} {rest} {root} {component} {row} {reason} {later} mapped tail)
  R267PhasesControl :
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
    {mapped : R267MappedCell chain (transitionCount front) (r264LocatedHead edge rest (controlRequest row))} ->
    {tail : R267BundleCells chain (appendTransitions front (MoreTransitions edge NoTransitions)) later} ->
    (0 phase : R267ControlPhases chain control (mappedHit mapped)) -> R267BundlePhases tail ->
    R267BundlePhases (R267CellsControl {chain} {front} {edge} {rest} {root} {control} {member} {row} {later} mapped tail)
