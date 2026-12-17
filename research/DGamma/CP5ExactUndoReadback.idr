module DGamma.CP5ExactUndoReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R61Evaluated
import DGamma.CP5L3R61Forward
import DGamma.Effects
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Faithful interpretation of a single inverse captured at an ACTUAL
||| advance. Only the local *input of the stored function* is arbitrary:
||| neither the native action nor its iterator is rerun at a new origin.
||| This is the readback necessary to observe full pointwise (19) controls.
public export
record ExactUndoReadback {name, key, world, error, gamma : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key} {first, last : SystemState name key value world error}
  {whole : Transitions first last} {stage : name -> Type} {effect : (actor : name) -> stage actor -> EffFn gamma}
  (model : ExactPhysicalRealization ne ke whole stage effect) where
  constructor MkExactUndoReadback
  decodeUndoLocal : name -> (p : CoeffectSpec key) -> gamma -> LocalState key value world p
  0 readPhysicalUndo : (label : L3R61Forward whole) -> (g : gamma) ->
    normalizeLocal @{ke} (componentProvisions (forwardComponent label))
      (snd (l3r61Evaluated label) (normalizeLocal @{ke} (componentProvisions (forwardComponent label))
        (decodeUndoLocal (forwardActor label) (componentProvisions (forwardComponent label)) g))) =
    normalizeLocal @{ke} (componentProvisions (forwardComponent label))
      (decodeUndoLocal (forwardActor label) (componentProvisions (forwardComponent label))
        (letterInverse effect (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model) label) g))

||| The physical accumulator is precisely the reverse stack of the captured
||| paper inverses on a represented local input. Normalization is the same
||| boundary used by the native push (Table 1 and Def. 51).
export
0 exactCapturedUndoReadback :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  {model : ExactPhysicalRealization ne ke whole stage effect} -> (readback : ExactUndoReadback model) ->
  {0 actor : name} -> {0 opening : Nat} -> {0 component : Component key value world error} ->
  {0 terminal, cut : SystemState name key value world error} -> {0 letters : List (L3R61Forward whole)} ->
  {0 before, after : LocalState key value world (componentProvisions component) ->
    LocalState key value world (componentProvisions component)} ->
  L3R61CapturedBlock ne ke actor whole opening component terminal cut before after letters ->
  (g : gamma) -> after (normalizeLocal @{ke} (componentProvisions component)
    (decodeUndoLocal readback actor (componentProvisions component) g)) =
  before (normalizeLocal @{ke} (componentProvisions component)
    (decodeUndoLocal readback actor (componentProvisions component)
      (undoExactLetters effect (map (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model)) letters) g)))
exactCapturedUndoReadback readback (L3R61CapturedDone _ _ _ _ _ _ _ _) g = Refl
exactCapturedUndoReadback {ke} {effect} {model} readback {actor} {component} {before}
    (L3R61CapturedStep ne ke actor whole opening component terminal {letters} located native stamp _ _ _ suffix) g =
  trans (exactCapturedUndoReadback readback suffix g) $
    trans (cong (before . normalizeLocal @{ke} (componentProvisions component) . snd (l3r61Evaluated label))
      (normalizeLocalIdempotent @{ke} (componentProvisions component)
        (decodeUndoLocal readback actor (componentProvisions component)
          (undoExactLetters effect (map (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model)) letters) g))))
      (cong before (readPhysicalUndo readback label
        (undoExactLetters effect (map (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model)) letters) g)))
  where
    0 label : L3R61Forward whole
    label = MkL3R61Forward ne ke actor component _ _ _ located before native stamp

0 pushedInput : {key, world : Type} -> {value : key -> Type} -> (ke : DecEq key) -> (p : CoeffectSpec key) ->
  (prior, latest : LocalState key value world p -> LocalState key value world p) -> (x : LocalState key value world p) ->
  pushLocalUndo @{ke} p prior latest (normalizeLocal @{ke} p x) = pushLocalUndo @{ke} p prior latest x
pushedInput ke p prior latest x = cong (prior . normalizeLocal @{ke} p . latest) (normalizeLocalIdempotent @{ke} p x)

0 captureInput :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {0 actor : name} -> {0 opening : Nat} -> {0 component : Component key value world error} ->
  {0 terminal, cut : SystemState name key value world error} -> {0 letters : List (L3R61Forward whole)} ->
  {0 before, after : LocalState key value world (componentProvisions component) ->
    LocalState key value world (componentProvisions component)} ->
  L3R61CapturedBlock ne ke actor whole opening component terminal cut before after letters ->
  ((input : LocalState key value world (componentProvisions component)) ->
    before (normalizeLocal @{ke} (componentProvisions component) input) = before input) ->
  (input : LocalState key value world (componentProvisions component)) ->
  after (normalizeLocal @{ke} (componentProvisions component) input) = after input
captureInput (L3R61CapturedDone _ _ _ _ _ _ _ _) prior input = prior input
captureInput {ke} {before} (L3R61CapturedStep ne ke actor whole opening component terminal located native stamp _ _ _ rest) _ input =
  captureInput rest (pushedInput ke (componentProvisions component) before
    (snd (l3r61Evaluated (MkL3R61Forward ne ke actor component _ _ _ located before native stamp)))) input

export
0 nonemptyCaptureInput :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {0 actor : name} -> {0 opening : Nat} -> {0 component : Component key value world error} ->
  {0 terminal, cut : SystemState name key value world error} -> {0 head : L3R61Forward whole} -> {0 rest : List (L3R61Forward whole)} ->
  {0 before, after : LocalState key value world (componentProvisions component) ->
    LocalState key value world (componentProvisions component)} ->
  L3R61CapturedBlock ne ke actor whole opening component terminal cut before after (head :: rest) ->
  (input : LocalState key value world (componentProvisions component)) ->
  after (normalizeLocal @{ke} (componentProvisions component) input) = after input
nonemptyCaptureInput {ke} {before} (L3R61CapturedStep ne ke actor whole opening component terminal located native stamp _ _ _ rest) input =
  captureInput rest (pushedInput ke (componentProvisions component) before
    (snd (l3r61Evaluated (MkL3R61Forward ne ke actor component _ _ _ located before native stamp)))) input
