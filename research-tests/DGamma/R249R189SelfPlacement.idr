module DGamma.R249R189SelfPlacement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R249LocatedRootFresh
import DGamma.R249R189EarliestRoots
import DGamma.R249R189RootsBeforeLife
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Frozen CP3 placement for this native tape without performing any hoist.
||| Every root clause is independently checked; the child clause is excluded
||| by the actual endpoint row shapes, not by an assumed empty support set.
public export
0 r249R189SelfPlacement :
  {initial, final : SystemState Nat R45Key R45Value Unit String} -> (trace : Transitions initial final) ->
  AlignedTransitions Nat R45Key Unit String R45Value r45NameEq r45KeyEq trace -> (order : List Nat) ->
  rawClosingActionAt Nat R45Key Unit String R45Value 0 trace = Just (OInsert 0 Root r45Child) ->
  rawClosingActionAt Nat R45Key Unit String R45Value 1 trace = Just (OInsert 1 Root r45Child) ->
  ((offset, actor : Nat) -> (parent : Parent Nat) -> (component : Component R45Key R45Value Unit String) ->
    rawClosingActionAt Nat R45Key Unit String R45Value (S (S offset)) trace = Just (OInsert actor parent component) -> Void) ->
  ((actor : Nat) -> (row : Fiber Nat R45Key R45Value Unit String) -> lookupFiber @{r45NameEq} actor (registry final) = Just row -> fiberParent row = Root) ->
  CanonicalInputPlacement Nat R45Key Unit String R45Value r45NameEq r45KeyEq final order trace trace
r249R189SelfPlacement trace aligned order first second noLate rootRows =
  MkCanonicalInputPlacement (sameExternalOrchestrationReflexiveSpike r45NameEq trace)
    (r249R189EarliestRoots trace first second noLate) (r249LocatedRootFresh r45NameEq r45KeyEq trace aligned)
    (\birth, life, lifecycle, owner => r249R189RootsBeforeLife trace first second noLate birth life lifecycle)
    (\actor, parent, member, fiber, found, child =>
      void (case trans (sym child) (rootRows actor fiber found) of Refl impossible))
