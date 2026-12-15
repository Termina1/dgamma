module DGamma.R269SweepCrossedImage

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.R269IdentifyPhysicalImage
import DGamma.R269Sweep
import DGamma.R269SweepCrossedOrigin

%default total
%unbound_implicits off

||| Identify the exact already mapped occurrence of this crossed cell.
public export
0 r269SweepCrossedImage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {lo, hi : Nat} -> R269Sweep lo hi chain -> {request : Action name key value world error} ->
  (hit : LocatedActionOccurrence request target) -> (slot : Nat) -> LTE lo slot -> LT slot hi ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit) = S slot ->
  locatedActionOrdinal hit = slot
r269SweepCrossedImage {chain} {lo} {hi} sweep hit slot lower upper exact =
  r269IdentifyPhysicalImage chain hit slot (S slot) (lteSuccRight reflexive) exact
    (\pick => trans (r269SweepCrossedOrigin sweep (atLocation pick)
      (replace {p = LTE lo} (sym (atOrdinal pick)) lower)
      (replace {p = \at => LT at hi} (sym (atOrdinal pick)) upper)) (cong S (atOrdinal pick)))
