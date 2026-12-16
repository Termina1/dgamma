module DGamma.CP5CanonicalSelectedControlCapital

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalOccurrenceCapital
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5NativeEpisodeAlignment
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
0 checkControlInWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {initial, end, start, finalState : SystemState name key value world error} ->
  {source : Transitions initial end} -> {target : Transitions start finalState} ->
  AlignedTransitions name key world error value ne ke source -> {word : List (Action name key value world error)} ->
  ({action : Action name key value world error} -> Elem action word -> ActionOccurs action source) ->
  CanonicalWord ne ke word target ->
  {before, afterState : SystemState name key value world error} -> (step : Transition before afterState) ->
  OccursIn step target -> isLifecycleAction (transitionAction step) = False -> OccurrenceCapital source step
checkControlInWord ne ke aligned read WordEnd step none control = void (noOccurrenceInEmpty none)
checkControlInWord ne ke aligned read (WordStep action tag checked tape labels) _ OccursHere control =
  capitalOfRecheckedControlOccurrence ne ke action control aligned (read Here) tag checked
checkControlInWord ne ke aligned read (WordStep action tag checked tape labels) step (OccursLater later) control =
  checkControlInWord ne ke aligned (read . There) labels step later control

private
0 wordOrigins : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, end : SystemState name key value world error} -> {source : Transitions initial end} ->
  (label : Nat -> Action name key value world error) -> (ids : List Nat) ->
  ((id : Nat) -> Elem id ids -> ActionOccurs (label id) source) ->
  {action : Action name key value world error} -> Elem action (map label ids) -> ActionOccurs action source
wordOrigins label [] found none = void (uninhabited none)
wordOrigins label (head :: rest) found Here = found head Here
wordOrigins label (head :: rest) found (There later) = wordOrigins label rest (\id, member => found id (There member)) later

||| All native control generators of the actually selected common tape
||| inherit capital from the authentic original reference labels. There is
||| no chronological-embedding assumption, so this also covers reoriented
||| complete uses of a key admitted by guard search.
export
0 selectedControlOccurrenceCapital : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> NativeEpisodeInputs protocol inputs ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  commonGuardSlots ne roster = first :: rest ->
  {0 empty : bindings (registry initial) = []} -> {0 catalogue : WordCatalogEntries protocol (map slotAction (first :: rest))} ->
  (selected : SelectedFromGuardSlots name key world error value ne ke protocol initial first rest empty catalogue) ->
  {before, afterState : SystemState name key value world error} -> (step : Transition before afterState) ->
  OccursIn step (certifiedTrace (wordExecution (checkedWordRun (nativeGuardWord (selectedWitness (selectedFromSlots selected)))))) ->
  isLifecycleAction (transitionAction step) = False -> OccurrenceCapital right step
selectedControlOccurrenceCapital {name} {key} {world} {error} {value} ne ke protocol initial {right} roster native first rest exact selected step present control =
  checkControlInWord ne ke (replayAligned (nativeRightReplay native))
    (wordOrigins (slotLabel first rest) (selectedWord (selectedFromSlots selected))
      (read (occurrenceEnumerationSound (numberSlots 0 (length (first :: rest))) (enumerated (selectedFromSlots selected)))))
    (wordEvidence (checkedWordRun (nativeGuardWord (selectedWitness (selectedFromSlots selected))))) step present control
  where
    0 read : Reorders (numberSlots 0 (length (first :: rest))) (selectedWord (selectedFromSlots selected)) ->
      (id : Nat) -> Elem id (selectedWord (selectedFromSlots selected)) -> ActionOccurs (slotLabel first rest id) right
    read perm id member = case readNumberedSlot (first :: rest) id (snd (reordersSameVertices perm id) member) of
      (slot ** (inRoster, observed)) => rewrite observed in commonGuardSlotOrigin ne roster
        (replace {p = Elem slot} (sym exact) inRoster)

private
0 readNativeWordMember : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  {action : Action name key value world error} -> {word : List (Action name key value world error)} ->
  CanonicalWord ne ke word trace -> ActionOccurs action trace -> Elem action word
readNativeWordMember (WordStep {actions} action tag checked rest next) (ActionOccursHere _ _ exact) =
  replace {p = \a => Elem a (action :: actions)} exact Here
readNativeWordMember (WordStep _ _ _ _ next) (ActionOccursLater _ _ tail) = There (readNativeWordMember next tail)

private
0 readLabelID : {name, key, world, error : Type} -> {value : key -> Type} ->
  (label : Nat -> Action name key value world error) -> (ids : List Nat) -> {action : Action name key value world error} ->
  Elem action (map label ids) -> (id : Nat ** (Elem id ids, label id = action))
readLabelID label [] none = void (uninhabited none)
readLabelID label (head :: _) Here = (head ** (Here, Refl))
readLabelID label (_ :: rest) (There later) = case readLabelID label rest later of
  (id ** (member, exact)) => (id ** (There member, exact))

||| Interpret an actual candidate action using the common roster. The
||| endpoint and static-source proofs use this, not a component comparison.
export
0 decodedSelectedAction : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  commonGuardSlots ne roster = first :: rest ->
  {0 empty : bindings (registry initial) = []} -> {0 catalogue : WordCatalogEntries protocol (map slotAction (first :: rest))} ->
  (selected : SelectedFromGuardSlots name key world error value ne ke protocol initial first rest empty catalogue) ->
  {action : Action name key value world error} ->
  ActionOccurs action (certifiedTrace (wordExecution (checkedWordRun (nativeGuardWord (selectedWitness (selectedFromSlots selected)))))) ->
  (slot : GuardSlot name key world error value ** (Elem slot (commonGuardSlots ne roster), slotAction slot = action))
decodedSelectedAction {name} {key} {world} {error} {value} ne ke protocol initial roster first rest exact selected actual = collect
  (readLabelID (slotLabel first rest) (selectedWord (selectedFromSlots selected))
    (readNativeWordMember (wordEvidence (checkedWordRun (nativeGuardWord (selectedWitness (selectedFromSlots selected))))) actual))
  where
    0 atLabel : (id : Nat) -> (slot : GuardSlot name key world error value) ->
      slotAt (first :: rest) id = Just slot -> slotLabel first rest id = slotAction slot
    atLabel id slot found = rewrite found in Refl

    0 collect : (id : Nat ** (Elem id (selectedWord (selectedFromSlots selected)), slotLabel first rest id = action)) ->
      (slot : GuardSlot name key world error value ** (Elem slot (commonGuardSlots ne roster), slotAction slot = action))
    collect (id ** (member, label)) = case readNumberedSlot (first :: rest) id
      (snd (reordersSameVertices (occurrenceEnumerationSound (numberSlots 0 (length (first :: rest))) (enumerated (selectedFromSlots selected))) id) member) of
      (slot ** (present, observed)) => (slot ** (replace {p = Elem slot} (sym exact) present, trans (sym (atLabel id slot observed)) label))
