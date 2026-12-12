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

||| Promote a physical occurrence locator on a genuinely stage-free target.
||| Every ActualForwardGenerator is handled, independent of its tag; any
||| iterator generator must be excluded by a separate source-shape proof.
export
0 forwardOccurrenceReplay : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 sourceFirst, sourceLast, targetFirst, targetLast : SystemState name key value world error} ->
  {0 source : Transitions sourceFirst sourceLast} -> {0 target : Transitions targetFirst targetLast} ->
  (0 locate : {0 before, after : SystemState name key value world error} -> (step : Transition before after) ->
    OccursIn step target -> ForwardOccurrenceReplay name key world error value source step) ->
  (0 noStage : (selected : name) -> IteratorStage name key world error value selected target -> Void) ->
  RelationalReplayCorrespondence name key world error value source target
forwardOccurrenceReplay {name} {key} {world} {error} {value} {source} {target} locate noStage =
  MkRelationalReplayCorrespondence
    (\actor, g => DPair.fst (origin actor g))
    (\observed, actor, g => DPair.snd (origin actor g) observed)
    (\actor, stage => void (noStage actor stage))
    (\actor, stage, _ => void (noStage actor stage))
  where
    0 origin : (selected : name) -> (g : TraceEffectGenerator name key world error value selected target) ->
      (found : TraceEffectGenerator name key world error value selected source **
        (observed : DecEq key) -> PartialMapsRelated (EffectStateEquivalence observed)
          (traceGeneratorMap found) (traceGeneratorMap g))
    origin selected (ActualForwardGenerator b e n k action tag checked occurs owns) =
      case locate (Fired {before = b} {afterState = e} n k action tag checked) occurs of
        MkForwardOccurrenceReplay b' e' n' k' action' tag' checked' occurs' matches _ maps =>
          (ActualForwardGenerator b' e' n' k' action' tag' checked' occurs'
            (trans (cong actionOwner matches) owns) ** maps)
    origin selected (IteratorForwardGenerator stage) = void (noStage selected stage)
    origin selected (IteratorYieldedGenerator stage _) = void (noStage selected stage)
