module DGamma.R266OriginalResidueSite

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R239PhysicalTail
import DGamma.R263SourceBodyCut
import DGamma.R264CoreCut
import DGamma.R264InteriorSource
import DGamma.R266MeasureCoreOccurrence
import DGamma.R266OccursOffset
import Decidable.Equality

%default total
%unbound_implicits off

||| Embed any exact original residual-core occurrence, without treating
||| the still-unconsumed bundle or exterior as part of the core.
public export
0 r266OriginalResidueSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, boundary, final, end, before, next : SystemState name key value world error} ->
  {word : List (Action name key value world error, RuleTag)} ->
  {core : Transitions first boundary} -> {bundle : Transitions boundary final} ->
  {cut : R263SourceBodyCut (appendTransitions core bundle) word} ->
  (inside : R264InteriorSource nameEq keyEq owner core bundle cut) ->
  {edge : Transition before next} -> (occ : OccursIn edge (coreResidue (innerCoreCut inside))) ->
  (outside : Transitions final end) ->
  R239MeasuredSite (transitionAction edge) (transitionTag edge) (r266OccursOffset occ)
    (appendTransitions (sourceResidue cut) outside)
r266OriginalResidueSite {bundle} inside {edge} occ outside =
  replace {p = \(_ ** suffix) => R239MeasuredSite (transitionAction edge) (transitionTag edge) (r266OccursOffset occ)
      (appendTransitions suffix outside)} (sym (actualInteriorResidue inside))
    (replace {p = R239MeasuredSite (transitionAction edge) (transitionTag edge) (r266OccursOffset occ)}
      (sym (appendTransitionsAssociative (coreResidue (innerCoreCut inside)) bundle outside))
      (r266MeasureCoreOccurrence (coreResidue (innerCoreCut inside)) occ (appendTransitions bundle outside)))
