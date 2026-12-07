module DGamma.CP5O19ExpandedControlReplaySpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19AttachedTransportSpike
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the two native controls of a registered name, not a lifecycle or
||| insertion tag. Source equations and lookups will refer to this same name.
public export
data O19LocalControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  name -> Action name key value world error -> Type where
  LocalRetire : {name, key, world, error : Type} -> {value : key -> Type} ->
    {controlled : name} -> O19LocalControl {name} {key} {world} {error} {value}
      controlled (ORetire controlled)
  LocalRemove : {name, key, world, error : Type} -> {value : key -> Type} ->
    {controlled : name} -> O19LocalControl {name} {key} {world} {error} {value}
      controlled (ORemove controlled)

export
0 o19ControlOrchestration :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  {controlled : name} -> (step : Transition before afterState) ->
  {action : Action name key value world error} ->
  O19LocalControl controlled action -> transitionAction step = action -> PaperOrchestrationStep step
o19ControlOrchestration step LocalRetire exact = PaperRetireStep exact
o19ControlOrchestration step LocalRemove exact = PaperRemoveStep exact

export
0 o19ControlOwner :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {controlled : name} -> {action : Action name key value world error} ->
  O19LocalControl controlled action -> actionOwner action = controlled
o19ControlOwner LocalRetire = Refl
o19ControlOwner LocalRemove = Refl

export
0 o19ControlRejectsInsertion :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {controlled : name} -> {action : Action name key value world error} ->
  O19LocalControl controlled action -> (child : name) -> (parent : Parent name) ->
  (component : Component key value world error) -> action = OInsert child parent component -> Void
o19ControlRejectsInsertion LocalRetire child parent component exact =
  case exact of Refl impossible
o19ControlRejectsInsertion LocalRemove child parent component exact =
  case exact of Refl impossible
