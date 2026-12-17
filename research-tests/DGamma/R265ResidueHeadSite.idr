module DGamma.R265ResidueHeadSite

import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail
import DGamma.R263SourceBodyCut
import DGamma.R264CoreCut
import DGamma.R264InteriorSource
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift the named physical head of the original residual core past the
||| attached bundle and exterior on the right, keeping ordinal zero.
public export
0 r265ResidueHeadSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, boundary, final, end : SystemState name key value world error} ->
  {word : List (Action name key value world error, RuleTag)} ->
  {core : Transitions first boundary} -> {bundle : Transitions boundary final} ->
  {cut : R263SourceBodyCut (appendTransitions core bundle) word} ->
  (inside : R264InteriorSource nameEq keyEq owner core bundle cut) ->
  {next : SystemState name key value world error} ->
  (edge : Transition (innerState (innerCoreCut inside)) next) -> (rest : Transitions next boundary) ->
  MoreTransitions edge rest = coreResidue (innerCoreCut inside) ->
  (outside : Transitions final end) ->
  R239MeasuredSite (transitionAction edge) (transitionTag edge) Z (appendTransitions (sourceResidue cut) outside)
r265ResidueHeadSite {bundle} inside edge rest exact outside =
  replace {p = \(_ ** suffix) => R239MeasuredSite (transitionAction edge) (transitionTag edge) Z
      (appendTransitions suffix outside)} (sym (actualInteriorResidue inside))
    (MkR239MeasuredSite (MkLocatedActionOccurrence _ _ NoTransitions edge
      (appendTransitions (appendTransitions rest bundle) outside) Refl
      (cong (\segment => appendTransitions (appendTransitions segment bundle) outside) exact)) Refl Refl)
