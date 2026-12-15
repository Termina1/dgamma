module DGamma.R265InspectInteriorHead

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R261AdvancePrefix
import DGamma.R263SourceBodyCut
import DGamma.R263SplitSourceBody
import DGamma.R264CoreCut
import DGamma.R264InteriorSource
import DGamma.R265ClassifyCoreHead
import DGamma.R265InteriorActive
import DGamma.R265InteriorAligned
import DGamma.R265ObserveCoreHead
import DGamma.R265ResidueHeadSite
import DGamma.R265SourceNeighbor
import DGamma.R265StrictResidualCount
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect exactly the first native strict-interior residual edge. The
||| source rôle and source coordinate are computed from the same head.
public export
0 r265InspectInteriorHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, boundary, final, end : SystemState name key value world error} ->
  {word : List (Action name key value world error, RuleTag)} ->
  {core : Transitions first boundary} -> {bundle : Transitions boundary final} ->
  {cut : R263SourceBodyCut (appendTransitions core bundle) word} ->
  (inside : R264InteriorSource nameEq keyEq owner core bundle cut) ->
  (leading : R261AdvancePrefix owner (appendTransitions core bundle) word) ->
  cut = r263SplitSourceBody leading ->
  AlignedTransitions name key world error value nameEq keyEq (appendTransitions core bundle) ->
  (outside : Transitions final end) -> R265SourceNeighbor nameEq keyEq owner cut outside
r265InspectInteriorHead {name} {key} {world} {error} {value} {nameEq} {keyEq} {owner} {cut}
    inside leading fromPrefix aligned outside =
  onHead (coreResidue (innerCoreCut inside)) (r265StrictResidualCount inside) examine
  where
    0 onHead : {from, to : SystemState name key value world error} ->
      (tape : Transitions from to) -> Not (transitionCount tape = Z) ->
      ({next : SystemState name key value world error} ->
        (edge : Transition from next) -> (rest : Transitions next to) -> MoreTransitions edge rest = tape ->
        R265SourceNeighbor nameEq keyEq owner cut outside) -> R265SourceNeighbor nameEq keyEq owner cut outside
    onHead NoTransitions nonempty _ = void (nonempty Refl)
    onHead (MoreTransitions edge rest) _ consume = consume edge rest Refl

    0 examine : {next : SystemState name key value world error} ->
      (edge : Transition (innerState (innerCoreCut inside)) next) -> (rest : Transitions next boundary) ->
      MoreTransitions edge rest = coreResidue (innerCoreCut inside) -> R265SourceNeighbor nameEq keyEq owner cut outside
    examine {next} edge rest exact = MkR265SourceNeighbor (innerState (innerCoreCut inside)) next edge
      (cong (\(at ** _) => at) (sym (actualInteriorResidue inside))) (r265ResidueHeadSite inside edge rest exact outside)
      (r265ClassifyCoreHead nameEq keyEq owner edge rest (r265InteriorActive inside leading fromPrefix aligned)
        (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym exact) (r265InteriorAligned inside aligned))
        (r265ObserveCoreHead inside edge rest exact))
