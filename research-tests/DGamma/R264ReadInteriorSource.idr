module DGamma.R264ReadInteriorSource

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R263SourceBodyCut
import DGamma.R264CoreCut
import DGamma.R264InsideResidueExact
import DGamma.R264InteriorSource
import DGamma.R264ReadCoreOccurrence
import DGamma.R264SplitCoreAt
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Slice the aligned original core, then read residual rows on that
||| slice, not on the bundle or on the returned target tape.
public export
0 r264ReadInteriorSource : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {first, boundary, final : SystemState name key value world error} ->
  {word : List (Action name key value world error, RuleTag)} ->
  (core : Transitions first boundary) -> (bundle : Transitions boundary final) ->
  ActorLifecycleCore nameEq owner core ->
  AlignedTransitions name key world error value nameEq keyEq (appendTransitions core bundle) ->
  (cut : R263SourceBodyCut (appendTransitions core bundle) word) ->
  LT (length word) (transitionCount core) -> R264InteriorSource nameEq keyEq owner core bundle cut
r264ReadInteriorSource {name} {key} {world} {error} {value} nameEq keyEq owner {word} core bundle grammar aligned cut strict =
  assemble (r264SplitCoreAt core grammar (length word) (lteSuccLeft strict))
  where
    0 assemble : R264CoreCut nameEq owner core (length word) -> R264InteriorSource nameEq keyEq owner core bundle cut
    assemble split = MkR264InteriorSource split strict (r264InsideResidueExact core bundle cut split)
      (r264ReadCoreOccurrence nameEq keyEq owner
        (snd (alignedAppendSplit (coreConsumed split) (coreResidue split)
          (replace {p = AlignedTransitions name key world error value nameEq keyEq}
            (sym (coreCutExact split)) (fst (alignedAppendSplit core bundle aligned)))))
        (coreResidueGrammar split))
