module DGamma.L2R51ForwardOccurrences

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.Core
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike

%default total
%unbound_implicits off

||| One producer-chosen physical source occurrence for a target transition.
||| Its check, action, actor and map stay together. The interface does not
||| identify equality proofs or select origins merely by comparing names.
public export
record ForwardOccurrenceReplay
  (name, key, world, error : Type) (value : key -> Type)
  {0 sourceFirst, sourceLast, targetBefore, targetAfter : SystemState name key value world error}
  (0 source : Transitions sourceFirst sourceLast)
  (0 target : Transition targetBefore targetAfter) where
  constructor MkForwardOccurrenceReplay
  originBefore : SystemState name key value world error
  originAfter : SystemState name key value world error
  originNameEq : DecEq name
  originKeyEq : DecEq key
  originAction : Action name key value world error
  originTag : RuleTag
  originChecked : checkedApplyAction @{originNameEq} @{originKeyEq} originAction originBefore = Just (originTag, originAfter)
  0 originOccurs : OccursIn (Fired {before = originBefore} {afterState = originAfter} originNameEq originKeyEq originAction originTag originChecked) source
  0 originSameAction : originAction = transitionAction target
  0 originSameTag : originTag = transitionTag target
  0 originMaps : (observed : DecEq key) -> PartialMapsRelated (EffectStateEquivalence observed)
    (partialEffectMap (Fired {before = originBefore} {afterState = originAfter} originNameEq originKeyEq originAction originTag originChecked))
    (partialEffectMap target)
