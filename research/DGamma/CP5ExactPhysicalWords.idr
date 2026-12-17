module DGamma.CP5ExactPhysicalWords

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactOwnerWords
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R60Unload
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61PrefixPlan
import DGamma.Effects
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Decorate a physical letter without running or reevaluating its callback.
public export
0 exactPhysicalLetter : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> (encode : SystemState name key value world error -> gamma) ->
  ((label : L3R61Forward whole) -> stage (forwardActor label)) ->
  L3R61Forward whole -> ExactLetter name gamma stage
exactPhysicalLetter encode stageAt label =
  MkExactLetter (forwardActor label) (stageAt label) (encode (actionBeforeState (forwardOccurrence label)))

||| Read back individual operations of a realized paper iterator family.
||| The close readback interprets a single native stored accumulator as a
||| reverse stack of the captured inverses, not a cancellation equation.
||| No arbitrary native rerun, or alignment with another tape, is required.
public export
record ExactPhysicalRealization {name, key, world, error, gamma : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key)
  {first, last : SystemState name key value world error} (whole : Transitions first last)
  (stage : name -> Type) (effect : (actor : name) -> stage actor -> EffFn gamma) where
  constructor MkExactPhysicalRealization
  encodePhysical : SystemState name key value world error -> gamma
  0 stageAtPhysical : (label : L3R61Forward whole) -> stage (forwardActor label)
  0 physicalFrame : {0 before, after : SystemState name key value world error} ->
    EffectStateRelated ke (projectEffectState @{ne} before) (projectEffectState @{ne} after) ->
    encodePhysical before = encodePhysical after
  0 physicalForward : (label : L3R61Forward whole) ->
    letterForward effect (exactPhysicalLetter encodePhysical stageAtPhysical label)
      (encodePhysical (actionBeforeState (forwardOccurrence label))) =
    encodePhysical (actionAfterState (forwardOccurrence label))
  0 physicalRecovery : (label : L3R61Forward whole) ->
    letterInverse effect (exactPhysicalLetter encodePhysical stageAtPhysical label)
      (encodePhysical (actionAfterState (forwardOccurrence label))) =
    encodePhysical (actionBeforeState (forwardOccurrence label))
  0 physicalClose : (closing : L3R60Unload whole) ->
    {0 selected : List (L3R61Forward whole)} ->
    {0 component : Component key value world error} -> {0 parent : Parent name} -> {0 bit : Bool} ->
    {0 table : OwnedTable key value (componentProvisions component)} ->
    {0 undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
    {0 view : View name (dependencies (componentDependencies component))} -> {0 outcome : Maybe error} ->
    L3R61CapturedBlock (unloadNameEq closing) (unloadKeyEq closing) (unloadActor closing) whole
      (locatedActionOrdinal (episodeBegin (unloadEpisode closing))) component (actionBeforeState (unloadAt closing))
      (actionAfterState (episodeBegin (unloadEpisode closing))) id undo selected ->
    (0 found : lookupFiber @{unloadNameEq closing} (unloadActor closing) (registry (actionBeforeState (unloadAt closing))) =
      Just (MkFiber component parent bit table (Unloading undo view outcome))) ->
    undoExactLetters effect (map (exactPhysicalLetter encodePhysical stageAtPhysical) selected)
      (encodePhysical (actionBeforeState (unloadAt closing))) = encodePhysical (actionAfterState (unloadAt closing))

export
0 exactPhysicalPartition : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> (encode : SystemState name key value world error -> gamma) ->
  (stageAt : (label : L3R61Forward whole) -> stage (forwardActor label)) ->
  {0 actor : name} -> {0 word, selected, complement : List (L3R61Forward whole)} ->
  L3R61Partition actor word selected complement ->
  ExactOwnerPartition {name} {gamma} {stage} actor (map (exactPhysicalLetter encode stageAt) word)
    (map (exactPhysicalLetter encode stageAt) selected) (map (exactPhysicalLetter encode stageAt) complement)
exactPhysicalPartition encode stageAt L3R61PartitionNil = ExactPartitionNil
exactPhysicalPartition encode stageAt (L3R61PartitionOwn own tail) =
  ExactPartitionOwn own (exactPhysicalPartition encode stageAt tail)
exactPhysicalPartition encode stageAt (L3R61PartitionOther apart tail) =
  ExactPartitionOther apart (exactPhysicalPartition encode stageAt tail)

||| Interpret the actual prefix; each normalized word is only a word of
||| paper maps at the original encoding. No native states are synthesized.
export
0 exactFoldPhysicalPrefix :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, cut, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> ExactIteratorPairwise name gamma stage effect ->
  {0 physical : Transitions first cut} -> {letters : List (L3R61Forward whole)} ->
  L3R61PrefixPlan ne ke whole physical letters ->
  (WitnessedLetters effect (map (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model)) letters)
    (encodePhysical model first),
   runExactLetters effect (map (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model)) letters)
    (encodePhysical model first) = encodePhysical model cut)
exactFoldPhysicalPrefix {effect} model _ (L3R61PrefixStart _ _ _) = (WitnessedNil effect, Refl)
exactFoldPhysicalPrefix model pairwise (L3R61PrefixFrame _ _ _ _ _ _ _ frame previous) =
  case exactFoldPhysicalPrefix model pairwise previous of
    (witnessed, reads) => (witnessed, trans reads (physicalFrame model frame))
exactFoldPhysicalPrefix {effect} {first} model pairwise (L3R61PrefixAdvance _ _ _ {letters} letter _ previous) =
  case exactFoldPhysicalPrefix model pairwise previous of
    (witnessed, reads) =>
      let 0 forward = physicalForward model letter
          0 recovers = trans (cong (letterInverse effect (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model) letter)) forward) (physicalRecovery model letter)
          0 traceRecovers = trans (cong (letterInverse effect (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model) letter) . letterForward effect (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model) letter)) reads) (trans recovers (sym reads))
          0 snoc = mapAppend (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model)) letters [letter] in
        (replace {p = \word => WitnessedLetters effect word (encodePhysical model first)} (sym snoc)
          (exactWitnessedSnoc effect (map (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model)) letters) witnessed traceRecovers
            (\probe => cong (\s => yieldAtLetter effect (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model) letter) s probe) (sym reads))),
         trans (cong (\word => runExactLetters effect word (encodePhysical model first)) snoc)
          (trans (exactLettersAppend effect (map (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model)) letters) [exactPhysicalLetter (encodePhysical model) (stageAtPhysical model) letter] (encodePhysical model first)) (trans (cong (letterForward effect (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model) letter)) reads) forward)))
exactFoldPhysicalPrefix {effect} model pairwise
    (L3R61PrefixClose _ _ _ closing Refl Refl inventory captured found previous) =
  case exactFoldPhysicalPrefix model pairwise previous of
    (witnessed, reads) =>
      case exactCancelOwner effect pairwise
        (exactPhysicalPartition (encodePhysical model) (stageAtPhysical model) inventory) witnessed of
        (remaining, cancels) => (remaining, trans (sym cancels)
          (trans (cong (undoExactLetters effect _) reads) (physicalClose model closing captured found)))
