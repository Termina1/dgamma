module DGamma.CP5ExactOwnerUndo

import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactOwnerWords
import DGamma.Effects
import Data.List
import Data.List.Elem

%default total
%unbound_implicits off

0 selectedOwners : {name, gamma : Type} -> {stages : name -> Type} -> {actor : name} ->
  {word, selected, rest : List (ExactLetter name gamma stages)} ->
  ExactOwnerPartition actor word selected rest ->
  (label : ExactLetter name gamma stages) -> Elem label selected -> letterOwner label = actor
selectedOwners ExactPartitionNil _ at = absurd at
selectedOwners (ExactPartitionOwn same _) _ Here = same
selectedOwners (ExactPartitionOwn _ tail) label (There later) = selectedOwners tail label later
selectedOwners (ExactPartitionOther _ tail) label later = selectedOwners tail label later

0 bubbleForward : {name, gamma : Type} -> {stage : name -> Type} ->
  (effect : (actor : name) -> stage actor -> EffFn gamma) -> ExactIteratorPairwise name gamma stage effect ->
  {0 head : ExactLetter name gamma stage} -> {0 before, after : List (ExactLetter name gamma stage)} -> {0 s : gamma} ->
  ((label : ExactLetter name gamma stage) -> Elem label before -> Not (letterOwner head = letterOwner label)) ->
  WitnessedLetters effect (head :: before ++ after) s ->
  WitnessedLetters effect (before ++ head :: after) s
bubbleForward effect laws {before = []} apart run = run
bubbleForward effect laws {before = label :: later} apart run =
  case fst (exactWitnessedSwap effect laws (apart label Here) run) of
    WitnessedCons _ recovers sameYield suffix => WitnessedCons effect recovers sameYield
      (bubbleForward effect laws (\next, there => apart next (There there)) suffix)

||| Group an owner first, retaining the actual inverse columns. Each moved
||| letter's original capture remains pointwise equal to the inverse it
||| yields in the pure reordered Γ computation (19). No native step moves.
export
0 exactGroupOwnerFirst : {name, gamma : Type} -> {stage : name -> Type} ->
  (effect : (actor : name) -> stage actor -> EffFn gamma) -> ExactIteratorPairwise name gamma stage effect ->
  {0 actor : name} -> {0 word, selected, complement : List (ExactLetter name gamma stage)} -> {0 s : gamma} ->
  ExactOwnerPartition actor word selected complement -> WitnessedLetters effect word s ->
  WitnessedLetters effect (selected ++ complement) s
exactGroupOwnerFirst effect laws ExactPartitionNil path = path
exactGroupOwnerFirst effect laws (ExactPartitionOwn _ selection) (WitnessedCons _ recovers sameYield suffix) =
  WitnessedCons effect recovers sameYield (exactGroupOwnerFirst effect laws selection suffix)
exactGroupOwnerFirst effect laws (ExactPartitionOther apart selection) (WitnessedCons _ recovers sameYield suffix) =
  bubbleForward effect laws (\label, at, same => apart (trans same (selectedOwners selection label at)))
    (WitnessedCons effect recovers sameYield (exactGroupOwnerFirst effect laws selection suffix))

||| The paired literal cursors have equal forward and yielded inverse as
||| paper maps. Captured origins may differ; no equality of those origins
||| or of either stored native accumulator is assumed.
public export
data ExactPaperProgram : {0 name, gamma : Type} -> {0 sl, sr : name -> Type} ->
  ((actor : name) -> sl actor -> EffFn gamma) -> ((actor : name) -> sr actor -> EffFn gamma) ->
  List (ExactLetter name gamma sl) -> List (ExactLetter name gamma sr) -> Type where
  EndExactProgram : {0 name, gamma : Type} -> {0 sl, sr : name -> Type} ->
    {0 left : (actor : name) -> sl actor -> EffFn gamma} -> {0 right : (actor : name) -> sr actor -> EffFn gamma} ->
    ExactPaperProgram left right [] []
  NextExactProgram : {0 name, gamma : Type} -> {0 sl, sr : name -> Type} ->
    {0 left : (actor : name) -> sl actor -> EffFn gamma} -> {0 right : (actor : name) -> sr actor -> EffFn gamma} ->
    {0 hL : ExactLetter name gamma sl} -> {0 hR : ExactLetter name gamma sr} ->
    {0 restL : List (ExactLetter name gamma sl)} -> {0 restR : List (ExactLetter name gamma sr)} ->
    (0 forwards : (s : gamma) -> letterForward left hL s = letterForward right hR s) ->
    (0 inverseAt : (s, x : gamma) -> yieldAtLetter left hL s x = yieldAtLetter right hR s x) ->
    ExactPaperProgram left right restL restR -> ExactPaperProgram left right (hL :: restL) (hR :: restR)

||| The actual saved inverse stacks agree on every Γ probe, not just probes
||| reached by a native tape. Each saved letter agrees with the empty-origin
||| owner-first paper yield, so the two programs use the very same origins.
export
0 exactUndoProgramsAgree : {name, gamma : Type} -> {sl, sr : name -> Type} ->
  {left : (actor : name) -> sl actor -> EffFn gamma} -> {right : (actor : name) -> sr actor -> EffFn gamma} ->
  {0 wl : List (ExactLetter name gamma sl)} -> {0 wr : List (ExactLetter name gamma sr)} -> {0 s : gamma} ->
  ExactPaperProgram left right wl wr -> WitnessedLetters left wl s -> WitnessedLetters right wr s ->
  (probe : gamma) -> undoExactLetters left wl probe = undoExactLetters right wr probe
exactUndoProgramsAgree EndExactProgram _ _ probe = Refl
exactUndoProgramsAgree {left} {right} {s} (NextExactProgram {hL} {hR} {restR} forwards inverseAt program)
    (WitnessedCons _ _ captureL runL) (WitnessedCons _ _ captureR runR) probe =
  trans (cong (letterInverse left hL) (exactUndoProgramsAgree program runL
    (replace {p = WitnessedLetters right restR} (sym (forwards s)) runR) probe))
    (trans (captureL (undoExactLetters right restR probe))
      (trans (inverseAt s (undoExactLetters right restR probe)) (sym (captureR (undoExactLetters right restR probe)))))
