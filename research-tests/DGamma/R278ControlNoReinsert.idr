module DGamma.R278ControlNoReinsert

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.R264ControlRow

%default total
%unbound_implicits off

||| The control's own pre-lookup and global raw insertion uniqueness forbid
||| a re-registration anywhere in the actual post-control suffix.
public export
0 r278ControlNoReinsert :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, before, afterState, last : SystemState name key value world error} -> (source : Transitions first last) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (earlier : Transitions first before) -> (edge : Transition before afterState) -> (later : Transitions afterState last) ->
  appendTransitions earlier (MoreTransitions edge later) = source ->
  {parent : Parent name} -> {controlled : name} -> {action : Action name key value world error} ->
  {control : O19LocalControl controlled action} -> R264ControlRow nameEq keyEq parent controlled control edge ->
  {a, b : SystemState name key value world error} ->
  (birth : Transition a b) -> OccursIn birth later -> (origin : Parent name) ->
  (component : Component key value world error) -> Not (transitionAction birth = OInsert controlled origin component)
r278ControlNoReinsert nameEq keyEq protocol source bundle unique earlier edge later split {controlled}
    row birth there origin component insertAction =
  o19PresentExcludesLaterBirth nameEq keyEq protocol source earlier (MoreTransitions edge later) split bundle unique
    controlled (controlFiber row) (controlLookup row) origin component
    (o19LocateNativeOccurrence (MoreTransitions edge later) birth (OccursLater there) (OInsert controlled origin component) insertAction)
