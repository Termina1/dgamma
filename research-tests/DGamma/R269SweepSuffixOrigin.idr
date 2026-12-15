module DGamma.R269SweepSuffixOrigin

import Control.Relation
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R243NodePhysicalOrigin
import DGamma.R269Sweep
import DGamma.R269SweepOrder

%default total
%unbound_implicits off

||| Beyond the final pending root, each actual node reads the same
||| absolute slot back through its sealed suffix map.
public export
0 r269SweepSuffixOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {lo, hi : Nat} -> R269Sweep lo hi chain -> {request : Action name key value world error} ->
  (hit : LocatedActionOccurrence request target) -> LT hi (locatedActionOrdinal hit) ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit) = locatedActionOrdinal hit
r269SweepSuffixOrigin R269SweepDone hit past = Refl
r269SweepSuffixOrigin (R269SweepStep {seal} {tail} {lo} cut later) hit past =
  r243NodePhysicalOrigin seal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence tail) hit)
    (locatedActionOrdinal hit) (locatedActionOrdinal hit) (r269SweepSuffixOrigin later hit past)
    (AdjacentSuffixOrdinal (replace {p = \at => LTE (S (S at)) (locatedActionOrdinal hit)} (sym cut)
      (transitive (LTESucc (r269SweepOrder later)) past)))
