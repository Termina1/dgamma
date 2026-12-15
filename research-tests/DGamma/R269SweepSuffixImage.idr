module DGamma.R269SweepSuffixImage

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.R269IdentifyPhysicalImage
import DGamma.R269Sweep
import DGamma.R269SweepSuffixOrigin

%default total
%unbound_implicits off

||| Any exact mapped source occurrence beyond the crossing interval
||| remains at its original physical slot.
public export
0 r269SweepSuffixImage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {lo, hi : Nat} -> R269Sweep lo hi chain -> {request : Action name key value world error} ->
  (hit : LocatedActionOccurrence request target) -> (original : Nat) -> LT hi original ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit) = original ->
  locatedActionOrdinal hit = original
r269SweepSuffixImage {chain} {hi} sweep hit original past exact =
  r269IdentifyPhysicalImage chain hit original original reflexive exact
    (\pick => trans (r269SweepSuffixOrigin sweep (atLocation pick)
      (replace {p = LT hi} (sym (atOrdinal pick)) past)) (atOrdinal pick))
