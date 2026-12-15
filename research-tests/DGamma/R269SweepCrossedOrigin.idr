module DGamma.R269SweepCrossedOrigin

import Control.Relation
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R243NodePhysicalOrigin
import DGamma.R268CompareAt
import DGamma.R269Sweep
import DGamma.R269SweepPrefixOrigin

%default total
%unbound_implicits off

||| Each cell in [lo, hi) is the original right neighbor moved left
||| once, even when a different cell has an identical action label.
public export
0 r269SweepCrossedOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {lo, hi : Nat} -> R269Sweep lo hi chain -> {request : Action name key value world error} ->
  (hit : LocatedActionOccurrence request target) -> LTE lo (locatedActionOrdinal hit) -> LT (locatedActionOrdinal hit) hi ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit) = S (locatedActionOrdinal hit)
r269SweepCrossedOrigin R269SweepDone hit lower upper = void (succNotLTEpred (transitive upper lower))
r269SweepCrossedOrigin (R269SweepStep {seal} {tail} {lo} cut later) hit lower upper =
  case r268CompareAt lo (locatedActionOrdinal hit) of
    Left inside => r243NodePhysicalOrigin seal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence tail) hit)
      (S (locatedActionOrdinal hit)) (S (locatedActionOrdinal hit)) (r269SweepCrossedOrigin later hit inside upper)
      (AdjacentSuffixOrdinal (replace {p = \at => LTE (S (S at)) (S (locatedActionOrdinal hit))} (sym cut) (LTESucc inside)))
    Right (Left same) => r243NodePhysicalOrigin seal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence tail) hit)
      lo (S (locatedActionOrdinal hit)) (trans (r269SweepPrefixOrigin later hit
        (replace {p = \at => LT at (S lo)} same reflexive)) (sym same))
      (replace {p = \at => AdjacentSwapOrdinalRelation at lo (S (locatedActionOrdinal hit))} (sym cut)
        (replace {p = \at => AdjacentSwapOrdinalRelation lo lo (S at)} same AdjacentMovedRightOrdinal))
    Right (Right earlier) => void (succNotLTEpred (transitive earlier lower))
