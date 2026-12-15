module DGamma.R266SeedCoreSites

import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail
import DGamma.R263SourceBodyCut
import DGamma.R264CoreCut
import DGamma.R264InteriorSource
import DGamma.R266CoreSites
import DGamma.R266OriginalResidueSite
import Decidable.Equality

%default total
%unbound_implicits off

||| Seed the physical window from the actual strict-interior source cut.
||| The embedding acts on every measured offset, not just the first head.
public export
0 r266SeedCoreSites : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, boundary, final, end, initial, reached : SystemState name key value world error} ->
  {word : List (Action name key value world error, RuleTag)} ->
  {core : Transitions first boundary} -> {bundle : Transitions boundary final} ->
  {cut : R263SourceBodyCut (appendTransitions core bundle) word} ->
  (inside : R264InteriorSource nameEq keyEq owner core bundle cut) ->
  (outside : Transitions final end) -> {tape : Transitions initial reached} -> {position : Nat} ->
  (0 transport : {request : Action name key value world error} -> {tag : RuleTag} -> {offset : Nat} ->
    R239MeasuredSite request tag offset (appendTransitions (sourceResidue cut) outside) ->
    R239MeasuredSite request tag (S position + offset) tape) ->
  R266CoreSites (coreResidue (innerCoreCut inside)) tape (S position)
r266SeedCoreSites inside outside transport =
  MkR266CoreSites (\occ => transport (r266OriginalResidueSite inside occ outside))
