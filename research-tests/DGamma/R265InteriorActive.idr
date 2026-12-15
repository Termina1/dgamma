module DGamma.R265InteriorActive

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R261AdvancePrefix
import DGamma.R263SourceBodyCut
import DGamma.R263SplitSourceBody
import DGamma.R264CoreCut
import DGamma.R264InteriorSource
import DGamma.R265ActiveAt
import DGamma.R265PrefixFinishActive
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Transport only along the actual equal cut, not an equality of
||| control summaries or names. In particular this is a source fact.
public export
0 r265InteriorActive : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, boundary, final : SystemState name key value world error} ->
  {word : List (Action name key value world error, RuleTag)} ->
  {core : Transitions first boundary} -> {bundle : Transitions boundary final} ->
  {cut : R263SourceBodyCut (appendTransitions core bundle) word} ->
  (inside : R264InteriorSource nameEq keyEq owner core bundle cut) ->
  (leading : R261AdvancePrefix owner (appendTransitions core bundle) word) ->
  cut = r263SplitSourceBody leading ->
  AlignedTransitions name key world error value nameEq keyEq (appendTransitions core bundle) ->
  R265ActiveAt nameEq owner (innerState (innerCoreCut inside))
r265InteriorActive {nameEq} {keyEq} {owner} inside leading actual aligned =
  replace {p = R265ActiveAt nameEq owner}
    (trans (sym (cong finishState actual)) (cong (\(at ** _) => at) (actualInteriorResidue inside)))
    (r265PrefixFinishActive nameEq keyEq owner leading aligned)
