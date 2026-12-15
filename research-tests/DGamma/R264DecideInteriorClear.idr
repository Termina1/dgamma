module DGamma.R264DecideInteriorClear

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R247BundleHasNoLifecycle
import DGamma.R262ExteriorViolation
import DGamma.R262InspectExterior
import DGamma.R263AppendClear
import DGamma.R263SourceBodyCut
import DGamma.R264AppendResidueHit
import DGamma.R264ClearFromOccurrences
import DGamma.R264CoreCut
import DGamma.R264InteriorSource
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect just the residual native core. In the actual R263 residue,
||| an observed first hit remains first, while clearance also needs the
||| independently certified non-lifecycle bundle.
public export
0 r264DecideInteriorClear : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {keyEq : DecEq key} -> (owner : name) ->
  {first, boundary, final : SystemState name key value world error} ->
  {word : List (Action name key value world error, RuleTag)} ->
  {core : Transitions first boundary} -> (bundle : Transitions boundary final) ->
  OrderedForcedRootBundle nameEq owner core [] bundle ->
  {cut : R263SourceBodyCut (appendTransitions core bundle) word} ->
  R264InteriorSource nameEq keyEq owner core bundle cut ->
  Either (R262ExteriorViolation owner (sourceResidue cut)) (NoLifecycleBy owner (sourceResidue cut))
r264DecideInteriorClear nameEq owner bundle ordered inside =
  replace {p = \suffix => Either (R262ExteriorViolation owner (DPair.snd suffix)) (NoLifecycleBy owner (DPair.snd suffix))}
    (sym (actualInteriorResidue inside)) (readCore (r262InspectExterior nameEq owner (coreResidue (innerCoreCut inside))))
  where
    0 readCore : Either (R262ExteriorViolation owner (coreResidue (innerCoreCut inside)))
        (NoLifecycleBy owner (coreResidue (innerCoreCut inside))) ->
      Either (R262ExteriorViolation owner (appendTransitions (coreResidue (innerCoreCut inside)) bundle))
        (NoLifecycleBy owner (appendTransitions (coreResidue (innerCoreCut inside)) bundle))
    readCore (Left hit) = Left (r264AppendResidueHit bundle hit)
    readCore (Right clear) = Right (r263AppendClear bundle clear
      (r264ClearFromOccurrences bundle (\_, site => r247BundleHasNoLifecycle ordered site)))
