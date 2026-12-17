module DGamma.CP5L3R15CrossedReductionPlacement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedOriginalRootOnly
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14CrossedReductionCoverage
import DGamma.CP5L3R15PlacementAtZero
import DGamma.CP5L3R15SurvivorAtZero
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Build placement for the given genuine reduction from its own coverage
||| and occurrence fold. This is placement of the reduced tape against
||| itself, as required by the finite Done sorter at the empty order.
public export
0 l3r15CrossedReductionPlacement : (side : Bool) ->
  (reduction : ClosingFreeReduction Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
  CanonicalInputPlacement Nat Void Unit Void (const Unit) (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (reducedFinal reduction) [] (reducedTrace reduction) (reducedTrace reduction)
l3r15CrossedReductionPlacement side reduction = l3r15PlacementAtZero
  (the (DecEq Nat) %search) (the (DecEq Void) %search) Refl
  (sameExternalOrchestrationReflexiveSpike (the (DecEq Nat) %search) (reducedTrace reduction))
  (l3r14CrossedReductionCoverage side reduction) zero
  where
    0 zero : {root : Nat} -> {component : Component Void (const Unit) Unit Void} ->
      (birth : LocatedActionOccurrence (OInsert root Root component) (reducedTrace reduction)) ->
      locatedActionOrdinal birth = 0
    zero birth = l3r15SurvivorAtZero (reductionDeletionDerivation reduction)
      (\origin => snd (l3r11CrossedOriginalRootOnly side origin)) birth
