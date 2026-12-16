module DGamma.R279BodyOrchestrationAt

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R279CoreOrchestrationCell
import DGamma.R279BundleOrchestrationCell

%default total
%unbound_implicits off

||| Keep the exact original native cut and the orchestration row reached by
||| the supplied body's physical occurrence. This package has no target cut.
public export
record R279BodyOrchestrationAt
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key} {owner : name}
  {first, before, afterState, last : SystemState name key value world error} {source : Transitions first last}
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source)
  (edge : Transition before afterState) where
  constructor MkR279BodyOrchestrationAt
  coreEnd : SystemState name key value world error
  originalCore : Transitions (blockStart block) coreEnd
  originalBundle : Transitions coreEnd (blockEnd block)
  0 originalBodyExact : appendTransitions originalCore originalBundle = blockBody block
  0 originalCoreGrammar : ActorLifecycleCore nameEq owner originalCore
  0 originalBundleGrammar : OrderedForcedRootBundle nameEq owner originalCore [] originalBundle
  0 orchestrationOrigin : Either (OccursIn edge originalCore, R279CoreOrchestrationCell nameEq keyEq owner edge)
    (OccursIn edge originalBundle, R279BundleOrchestrationCell nameEq keyEq owner originalCore edge)
