module DGamma.CP5L3R51OriginalForwardFrame

import DGamma.Calculus
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionFrames
import DGamma.CP5L3R51DefinedAgainstJust
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the defined image of the actual Table-1 generator at its physical
||| source, keeping it distinct from the physical post-state projection.
public export
0 l3r51OriginalForwardFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} ->
  (edgeNameEq : DecEq name) -> (edgeKeyEq : DecEq key) ->
  (before, afterState : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{edgeNameEq} @{edgeKeyEq} action before = Just (tag, afterState)) ->
  (0 occurs : OccursIn (Fired {before = before} {afterState = afterState}
    edgeNameEq edgeKeyEq action tag checked) trace) ->
  (image : EffectState name key value world **
    (runTraceEffectTransformation (TraceGenerator
      (ActualForwardGenerator before afterState edgeNameEq edgeKeyEq action tag checked occurs Refl))
      (projectEffectState @{edgeNameEq} before) = Just image,
     EffectStateRelated edgeKeyEq image (projectEffectState @{edgeNameEq} afterState)))
l3r51OriginalForwardFrame edgeNameEq edgeKeyEq before afterState action tag checked occurs =
  case actualTransitionEffectFrame edgeNameEq edgeKeyEq action tag before afterState checked of
    MkActualEffectFrame related => l3r51DefinedAgainstJust related
