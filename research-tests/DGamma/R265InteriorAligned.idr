module DGamma.R265InteriorAligned

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R263SourceBodyCut
import DGamma.R264CoreCut
import DGamma.R264InteriorSource
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Read aligned residual core edges under the reached cursor's actual
||| dictionaries. The bundle stays a separate right operand.
public export
0 r265InteriorAligned : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, boundary, final : SystemState name key value world error} ->
  {word : List (Action name key value world error, RuleTag)} ->
  {core : Transitions first boundary} -> {bundle : Transitions boundary final} ->
  {cut : R263SourceBodyCut (appendTransitions core bundle) word} ->
  (inside : R264InteriorSource nameEq keyEq owner core bundle cut) ->
  AlignedTransitions name key world error value nameEq keyEq (appendTransitions core bundle) ->
  AlignedTransitions name key world error value nameEq keyEq (coreResidue (innerCoreCut inside))
r265InteriorAligned {name} {key} {world} {error} {value} {nameEq} {keyEq} {bundle} {cut} inside aligned =
  fst (alignedAppendSplit (coreResidue (innerCoreCut inside)) bundle
    (replace {p = \(_ ** suffix) => AlignedTransitions name key world error value nameEq keyEq suffix}
      (actualInteriorResidue inside)
      (snd (alignedAppendSplit (sourceConsumed cut) (sourceResidue cut)
        (replace {p = AlignedTransitions name key world error value nameEq keyEq}
          (sym (sourceBodyExact cut)) aligned)))))
