module DGamma.CP5L3R7SamePhysicalBirthMetadata

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Equality of authenticated generation stamps identifies two physical
||| Inserts on the same tape. Exact metadata follows from actual readback.
||| No global raw-name uniqueness, rank equality, or protocol is needed.
export
0 l3r7SamePhysicalBirthMetadata :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} ->
  (tape : Transitions initial finalState) ->
  {leftActor, rightActor : name} -> {leftParent, rightParent : Parent name} ->
  {leftComponent, rightComponent : Component key value world error} ->
  (left : LocatedActionOccurrence (OInsert leftActor leftParent leftComponent) tape) ->
  (right : LocatedActionOccurrence (OInsert rightActor rightParent rightComponent) tape) ->
  (0 exact : locatedRegistrationGeneration left = locatedRegistrationGeneration right) ->
  (leftActor = rightActor, (leftParent, leftComponent) = (rightParent, rightComponent))
l3r7SamePhysicalBirthMetadata {name} {key} {world} {error} {value}
  tape {leftActor} {rightActor} {leftParent} {rightParent} {leftComponent} {rightComponent} left right exact =
  inject (justInjective (trans (sym (rawClosingActionAtLocated name key world error value tape
    (OInsert leftActor leftParent leftComponent) left))
    (trans (cong (\at => rawClosingActionAt name key world error value at tape) (cong generationBirthOrdinal exact))
      (rawClosingActionAtLocated name key world error value tape (OInsert rightActor rightParent rightComponent) right))))
  where
    0 inject : OInsert {name} {key} {world} {error} {value} leftActor leftParent leftComponent =
        OInsert rightActor rightParent rightComponent ->
      (leftActor = rightActor, (leftParent, leftComponent) = (rightParent, rightComponent))
    inject exactAction = (cong actionOwner exactAction, justInjective (cong metadata exactAction))
      where
        metadata : Action name key value world error -> Maybe (Parent name, Component key value world error)
        metadata (OInsert _ parent component) = Just (parent, component)
        metadata _ = Nothing
