module DGamma.L2R72PairedRetireExternal

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R5Extensional
import DGamma.L2R72ClassifyExternal

%default total
%unbound_implicits off

||| Two checked Retires of the same name are matched only if both physical
||| sources classify the row as Root. Extensional lookup excludes mixed roles.
export
0 pairedRetireExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (tag : RuleTag) ->
  (oldBefore, oldAfter, newBefore, newAfter : SystemState name key value world error) ->
  (0 oldChecked : checkedApplyAction @{ne} @{ke} (ORetire actor) oldBefore = Just (tag, oldAfter)) ->
  (0 newChecked : checkedApplyAction @{ne} @{ke} (ORetire actor) newBefore = Just (tag, newAfter)) ->
  {oldEnd, newEnd : SystemState name key value world error} ->
  (oldTail : Transitions oldAfter oldEnd) -> (newTail : Transitions newAfter newEnd) ->
  (0 sourceFrame : RegistryExtensional name key world error value ne oldBefore newBefore) ->
  SameExternalOrchestration ne oldTail newTail ->
  SameExternalOrchestration ne (MoreTransitions (Fired {before = oldBefore} {afterState = oldAfter} ne ke (ORetire actor) tag oldChecked) oldTail)
    (MoreTransitions (Fired {before = newBefore} {afterState = newAfter} ne ke (ORetire actor) tag newChecked) newTail)
pairedRetireExternal {name} {key} {world} {error} {value} ne ke actor tag oldBefore oldAfter newBefore newAfter
    oldChecked newChecked oldTail newTail sourceFrame rest =
  case (classifyExternal ne oldEdge, classifyExternal ne newEdge) of
    (Yes left, Yes right) => MatchExternalInput (ORetire actor) oldEdge oldTail left newEdge newTail right Refl Refl rest
    (No left, No right) => SkipLeftInternal oldEdge oldTail left (SkipRightInternal newEdge newTail right rest)
    (Yes left, No right) => void (right (follow oldBefore oldAfter newBefore newAfter oldChecked newChecked
      (extensionalLookup sourceFrame actor) left))
    (No left, Yes right) => void (left (follow newBefore newAfter oldBefore oldAfter newChecked oldChecked
      (sym (extensionalLookup sourceFrame actor)) right))
  where
    0 oldEdge : Transition oldBefore oldAfter
    oldEdge = Fired {before = oldBefore} {afterState = oldAfter} ne ke (ORetire actor) tag oldChecked

    0 newEdge : Transition newBefore newAfter
    newEdge = Fired {before = newBefore} {afterState = newAfter} ne ke (ORetire actor) tag newChecked

    0 follow : (a, b, c, d : SystemState name key value world error) ->
      (0 left : checkedApplyAction @{ne} @{ke} (ORetire actor) a = Just (tag, b)) ->
      (0 right : checkedApplyAction @{ne} @{ke} (ORetire actor) c = Just (tag, d)) ->
      (0 rowFrame : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry a) = lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry c)) ->
      RootOrchestrationStep ne (Fired {before = a} {afterState = b} ne ke (ORetire actor) tag left) ->
      RootOrchestrationStep ne (Fired {before = c} {afterState = d} ne ke (ORetire actor) tag right)
    follow a b c d left right rowFrame (RootInsertStep label) = case label of Refl impossible
    follow a b c d left right rowFrame (RootRemoveStep _ _ _ label) = case label of Refl impossible
    follow a b c d left right rowFrame (RootRetireStep row found parent label) =
      case label of Refl => RootRetireStep row (trans (sym rowFrame) found) parent Refl
