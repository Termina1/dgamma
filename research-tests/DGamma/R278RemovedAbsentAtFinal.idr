module DGamma.R278RemovedAbsentAtFinal

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R278CheckedRemoveMissing
import DGamma.R278AbsentNoBirthSpine
import DGamma.R278ControlNoReinsert

%default total
%unbound_implicits off

||| On the original tape, a successful Remove with unique raw insertions
||| leaves the actor absent all the way through the literal final suffix.
public export
0 r278RemovedAbsentAtFinal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, before, afterState, last : SystemState name key value world error} -> (source : Transitions first last) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (earlier : Transitions first before) -> (edge : Transition before afterState) -> (later : Transitions afterState last) ->
  appendTransitions earlier (MoreTransitions edge later) = source ->
  {parent : Parent name} -> {controlled : name} -> R264ControlRow nameEq keyEq parent controlled LocalRemove edge ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled (registry last) = Nothing
r278RemovedAbsentAtFinal nameEq keyEq protocol source bundle unique earlier edge later split {controlled} row =
  r278AbsentNoBirthSpine nameEq keyEq controlled later
    (snd (alignedAppendSplit (MoreTransitions edge NoTransitions) later
      (snd (alignedAppendSplit earlier (MoreTransitions edge later)
        (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) (replayAligned bundle))))))
    (r278ControlNoReinsert nameEq keyEq protocol source bundle unique earlier edge later split row)
    (r278CheckedRemoveMissing nameEq row)
