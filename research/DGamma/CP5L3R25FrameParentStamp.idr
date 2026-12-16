module DGamma.CP5L3R25FrameParentStamp

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R23StampStep
import DGamma.CP5L3R25PresentChildForbidsRemove
import Decidable.Equality

%default total
%unbound_implicits off

||| Given a genuine present child, step the parent's exact live stamp:
||| neither an own reinsertion nor an own removal can succeed here.
public export
0 l3r25FrameParentStamp :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (child, parent : name) ->
  (stamp : RegistrationGeneration name) -> (site : Nat) -> (live : GenerationEnvironment name) ->
  (before, afterState : SystemState name key value world error) ->
  (childCell, parentCell : Fiber name key value world error) ->
  lookupFiber @{nameEq} child (registry before) = Just childCell -> fiberParent childCell = ChildOf parent ->
  lookupFiber @{nameEq} parent (registry before) = Just parentCell ->
  lookupCurrentGeneration @{nameEq} parent live = Just stamp ->
  (op : Action name key value world error) -> (tag : RuleTag) ->
  applyAction @{nameEq} @{keyEq} op before = Just (tag, afterState) ->
  lookupCurrentGeneration @{nameEq} parent (advanceGenerationEnvironment @{nameEq} site op live) = Just stamp
l3r25FrameParentStamp nameEq keyEq child parent stamp site live before afterState childCell parentCell
  childFound owned parentFound current op tag raw =
    case l3r23StampStep nameEq keyEq parent stamp site live before afterState parentCell parentFound current op tag raw of
      Left (next, _) => next
      Right removes => void (l3r25PresentChildForbidsRemove nameEq keyEq child parent before afterState tag
        childCell childFound owned op raw removes)
