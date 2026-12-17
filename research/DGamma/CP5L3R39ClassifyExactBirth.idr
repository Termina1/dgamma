module DGamma.CP5L3R39ClassifyExactBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R23PhysicalClassification
import DGamma.CP5L3R23ScanPhysicalBirth
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5RawClosingRankSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect this supplied location, not a separately selected raw birth.
||| The selected scanner head is fixed by the exact physical readback.
public export
0 l3r39ClassifyExactBirth :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  {child, parent : name} -> {component : Component key value world error} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex tape index events ->
  (birth : LocatedGeneratedRegistration child parent component tape) ->
  L3R23PhysicalClassification nameEq tape events child parent component (registrationOrdinal birth)
l3r39ClassifyExactBirth {name} {key} {world} {error} {value} {tape} {child} {parent} {component} scanned
    (MkLocatedGeneratedRegistration before born prior edge rest shape split) =
  l3r23ScanPhysicalBirth scanned child parent component (transitionCount prior)
    (rawClosingActionAtLocated name key world error value tape (OInsert child (ChildOf parent) component)
      (MkLocatedActionOccurrence before born prior edge rest shape split))
