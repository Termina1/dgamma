module DGamma.R269SweepPrefixOrigin

import Control.Relation
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R243NodePhysicalOrigin
import DGamma.R269Sweep

%default total
%unbound_implicits off

||| Strictly before the first crossing, the original prefix slot stays.
public export
0 r269SweepPrefixOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {lo, hi : Nat} -> R269Sweep lo hi chain -> {request : Action name key value world error} ->
  (hit : LocatedActionOccurrence request target) -> LT (locatedActionOrdinal hit) lo ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit) = locatedActionOrdinal hit
r269SweepPrefixOrigin R269SweepDone hit past = Refl
r269SweepPrefixOrigin (R269SweepStep {seal} {tail} cut later) hit beforeCut =
  r243NodePhysicalOrigin seal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence tail) hit)
    (locatedActionOrdinal hit) (locatedActionOrdinal hit) (r269SweepPrefixOrigin later hit (lteSuccRight beforeCut))
    (AdjacentPrefixOrdinal (replace {p = LT (locatedActionOrdinal hit)} (sym cut) beforeCut))
