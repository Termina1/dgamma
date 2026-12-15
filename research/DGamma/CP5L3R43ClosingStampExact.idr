module DGamma.CP5L3R43ClosingStampExact

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R39BirthActivationStamp
import DGamma.CP5L3R43BirthScanIndex
import DGamma.CP5L3R43ParentAtBirth
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Any supplied portable read agrees with the actual closing activation
||| at precisely this child birth, not at another occurrence of its name.
public export
0 l3r43ClosingStampExact :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalState : SystemState name key value world error} -> {tape : Transitions initial finalState} ->
  {child, parent : name} -> {component : Component key value world error} ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  (birth : LocatedGeneratedRegistration child parent component tape) ->
  (readback : L3R43ParentAtBirth nameEq birth) ->
  (closing : L3R23ClosingCut nameEq tape child parent component (registrationOrdinal birth)) ->
  parentBirthStamp readback = activationParentGeneration (deletedActivation (closureAtBirth closing))
l3r43ClosingStampExact {nameEq} {child} {parent} {component} aligned birth readback closing =
  justInjective (trans (sym (parentStampRead readback))
    (trans (cong (lookupCurrentGeneration @{nameEq} parent)
      (l3r43BirthScanIndex birth (parentPrefixScan readback) (closingPrefix closing)))
      (l3r39BirthActivationStamp aligned (closingPrefix closing) child parent component
        (deletedActivation (closureAtBirth closing)) (deletedActivationPresent (closureAtBirth closing)))))
