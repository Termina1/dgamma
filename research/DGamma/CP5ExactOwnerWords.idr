module DGamma.CP5ExactOwnerWords

import DGamma.CP5ExactGuardLegal
import DGamma.Effects
import Data.List
import Data.List.Elem

%default total
%unbound_implicits off

||| There is exactly one forward and one captured inverse per paper letter.
||| The inverse origin is the physical origin, not a rescheduled native cut.
public export
record ExactLetter (name, gamma : Type) (stage : name -> Type) where
  constructor MkExactLetter
  letterOwner : name
  letterStage : stage letterOwner
  letterOrigin : gamma

parameters {name, gamma : Type} {stage : name -> Type}
           (effect : (actor : name) -> stage actor -> EffFn gamma)
  public export
  letterForward : ExactLetter name gamma stage -> gamma -> gamma
  letterForward (MkExactLetter actor current _) = fst . effect actor current

  public export
  letterInverse : ExactLetter name gamma stage -> gamma -> gamma
  letterInverse (MkExactLetter actor current origin) = snd (effect actor current origin)

  public export
  runExactLetters : List (ExactLetter name gamma stage) -> gamma -> gamma
  runExactLetters [] s = s
  runExactLetters (head :: rest) s = runExactLetters rest (letterForward head s)

  public export
  undoExactLetters : List (ExactLetter name gamma stage) -> gamma -> gamma
  undoExactLetters [] s = s
  undoExactLetters (head :: rest) s = letterInverse head (undoExactLetters rest s)

  public export
  yieldAtLetter : ExactLetter name gamma stage -> gamma -> gamma -> gamma
  yieldAtLetter (MkExactLetter actor current _) s = snd (effect actor current s)

  ||| A captured inverse need recover only the state at which this forward
  ||| is used. This is not a global retraction law for the captured map.
  public export
  data WitnessedLetters : List (ExactLetter name gamma stage) -> gamma -> Type where
    WitnessedNil : {0 s : gamma} -> WitnessedLetters [] s
    WitnessedCons : {0 head : ExactLetter name gamma stage} ->
      {0 rest : List (ExactLetter name gamma stage)} -> {0 s : gamma} ->
      (0 recovers : letterInverse head (letterForward head s) = s) ->
      (0 sameYield : (probe : gamma) -> letterInverse head probe = yieldAtLetter head s probe) ->
      WitnessedLetters rest (letterForward head s) -> WitnessedLetters (head :: rest) s

  export
  0 exactLettersRecover : {0 word : List (ExactLetter name gamma stage)} -> {0 s : gamma} ->
    WitnessedLetters word s -> undoExactLetters word (runExactLetters word s) = s
  exactLettersRecover WitnessedNil = Refl
  exactLettersRecover (WitnessedCons {head} recover _ rest) =
    trans (cong (letterInverse head) (exactLettersRecover rest)) recover

  export
  0 exactWitnessedSwap : ExactIteratorPairwise name gamma stage effect ->
    {0 left, right : ExactLetter name gamma stage} -> {0 rest : List (ExactLetter name gamma stage)} -> {0 s : gamma} ->
    Not (letterOwner left = letterOwner right) -> WitnessedLetters (left :: right :: rest) s ->
    (WitnessedLetters (right :: left :: rest) s,
     runExactLetters (left :: right :: rest) s = runExactLetters (right :: left :: rest) s)
  exactWitnessedSwap pairwise {left = MkExactLetter a l x} {right = MkExactLetter b r y} {rest} {s} apart
      (WitnessedCons recL yieldL (WitnessedCons recR yieldR tail)) =
    let 0 lr = exactWordCommute pairwise a b apart (ExactForward l) (ExactForward r) s
        0 leftAtNew = trans (cong (snd (effect a l x)) (sym lr))
          (trans (sym (exactWordCommute pairwise a b apart (ExactInverse l x) (ExactForward r) (fst (effect a l s))))
            (cong (fst . effect b r) recL)) in
      (WitnessedCons (rightRecovery pairwise apart recL recR)
         (\probe => trans (yieldR probe)
            (exactStageStable pairwise b a (\eq => apart (sym eq)) r (ExactForward l) s probe))
         (WitnessedCons leftAtNew
           (\probe => trans (yieldL probe)
             (sym (exactStageStable pairwise a b apart l (ExactForward r) s probe)))
           (replace {p = WitnessedLetters rest} lr tail)),
       cong (runExactLetters rest) lr)
    where
      -- Apply the actual left undo to right's original recovery.
      0 rightRecovery : ExactIteratorPairwise name gamma stage effect -> Not (a = b) ->
        snd (effect a l x) (fst (effect a l s)) = s ->
        snd (effect b r y) (fst (effect b r (fst (effect a l s)))) = fst (effect a l s) ->
        snd (effect b r y) (fst (effect b r s)) = s
      rightRecovery laws distinct undoL undoR =
        trans (cong (snd (effect b r y) . fst . effect b r) (sym undoL))
          (trans (cong (snd (effect b r y))
                    (exactWordCommute laws a b distinct (ExactInverse l x) (ExactForward r) (fst (effect a l s))))
            (trans (exactWordCommute laws a b distinct (ExactInverse l x) (ExactInverse r y)
                      (fst (effect b r (fst (effect a l s)))))
              (trans (cong (snd (effect a l x)) undoR) undoL)))

  export
  0 exactBubble : ExactIteratorPairwise name gamma stage effect ->
    {0 head : ExactLetter name gamma stage} -> {0 before, after : List (ExactLetter name gamma stage)} -> {0 s : gamma} ->
    ((letter : ExactLetter name gamma stage) -> Elem letter before -> Not (letterOwner head = letterOwner letter)) ->
    WitnessedLetters (head :: before ++ after) s ->
    (WitnessedLetters (before ++ head :: after) s,
     runExactLetters (head :: before ++ after) s = runExactLetters (before ++ head :: after) s)
  exactBubble {before = []} _ _ witnessed = (witnessed, Refl)
  exactBubble {head} {before = next :: rest} pairwise apart witnessed =
    case exactWitnessedSwap pairwise (apart next Here) witnessed of
      (WitnessedCons _ recover sameYield tail, same) =>
        case exactBubble {before = rest} pairwise (\letter, at => apart letter (There at)) tail of
          (reordered, ends) => (WitnessedCons recover sameYield reordered, trans same ends)

||| Stable partition of the same captured letters, preserving both subwords.
public export
data ExactOwnerPartition : {0 name, gamma : Type} -> {0 stage : name -> Type} ->
  (actor : name) -> (word, selected, complement : List (ExactLetter name gamma stage)) -> Type where
  ExactPartitionNil : {0 name, gamma : Type} -> {0 stage : name -> Type} -> {0 actor : name} ->
    ExactOwnerPartition {name} {gamma} {stage} actor [] [] []
  ExactPartitionOwn : {0 name, gamma : Type} -> {0 stage : name -> Type} -> {0 actor : name} ->
    {0 head : ExactLetter name gamma stage} -> {0 word, selected, complement : List (ExactLetter name gamma stage)} ->
    (0 own : letterOwner head = actor) -> ExactOwnerPartition actor word selected complement ->
    ExactOwnerPartition actor (head :: word) (head :: selected) complement
  ExactPartitionOther : {0 name, gamma : Type} -> {0 stage : name -> Type} -> {0 actor : name} ->
    {0 head : ExactLetter name gamma stage} -> {0 word, selected, complement : List (ExactLetter name gamma stage)} ->
    (0 other : Not (letterOwner head = actor)) -> ExactOwnerPartition actor word selected complement ->
    ExactOwnerPartition actor (head :: word) selected (head :: complement)

0 exactPartitionForeign : {name, gamma : Type} -> {stage : name -> Type} ->
  {actor : name} -> {word, selected, complement : List (ExactLetter name gamma stage)} ->
  ExactOwnerPartition actor word selected complement -> (letter : ExactLetter name gamma stage) ->
  Elem letter complement -> Not (letterOwner letter = actor)
exactPartitionForeign ExactPartitionNil _ at = absurd at
exactPartitionForeign (ExactPartitionOwn _ tail) letter at = exactPartitionForeign tail letter at
exactPartitionForeign (ExactPartitionOther apart _) _ Here = apart
exactPartitionForeign (ExactPartitionOther _ tail) letter (There at) = exactPartitionForeign tail letter at

parameters {name, gamma : Type} {stage : name -> Type}
           (effect : (actor : name) -> stage actor -> EffFn gamma)
  export
  0 exactGroupOwnerLast : ExactIteratorPairwise name gamma stage effect ->
    {0 actor : name} -> {0 word, selected, complement : List (ExactLetter name gamma stage)} -> {0 s : gamma} ->
    ExactOwnerPartition actor word selected complement -> WitnessedLetters effect word s ->
    (WitnessedLetters effect (complement ++ selected) s,
     runExactLetters effect word s = runExactLetters effect (complement ++ selected) s)
  exactGroupOwnerLast pairwise ExactPartitionNil witnessed = (witnessed, Refl)
  exactGroupOwnerLast pairwise (ExactPartitionOther _ partition) (WitnessedCons _ recovers sameYield tail) =
    case exactGroupOwnerLast pairwise partition tail of
      (grouped, same) => (WitnessedCons effect recovers sameYield grouped, same)
  exactGroupOwnerLast pairwise (ExactPartitionOwn own partition) (WitnessedCons _ recovers sameYield tail) =
    case exactGroupOwnerLast pairwise partition tail of
      (grouped, same) => case exactBubble effect pairwise
          (\letter, at, eq => exactPartitionForeign partition letter at (trans (sym eq) own))
          (WitnessedCons effect recovers sameYield grouped) of
        (moved, ends) => (moved, trans same ends)

  export
  0 exactLettersAppend : (before : List (ExactLetter name gamma stage)) ->
    (after : List (ExactLetter name gamma stage)) -> (s : gamma) ->
    runExactLetters effect (before ++ after) s = runExactLetters effect after (runExactLetters effect before s)
  exactLettersAppend [] after s = Refl
  exactLettersAppend (head :: before) after s = exactLettersAppend before after (letterForward effect head s)

  export
  0 exactWitnessedSnoc : (before : List (ExactLetter name gamma stage)) ->
    {0 next : ExactLetter name gamma stage} -> {0 s : gamma} ->
    WitnessedLetters effect before s ->
    letterInverse effect next (letterForward effect next (runExactLetters effect before s)) = runExactLetters effect before s ->
    ((probe : gamma) -> letterInverse effect next probe = yieldAtLetter effect next (runExactLetters effect before s) probe) ->
    WitnessedLetters effect (before ++ [next]) s
  exactWitnessedSnoc [] (WitnessedNil _) recovers sameYield = WitnessedCons effect recovers sameYield (WitnessedNil effect)
  exactWitnessedSnoc (head :: before) (WitnessedCons _ recovers sameYield witnessed) next nextYield =
    WitnessedCons effect recovers sameYield (exactWitnessedSnoc before witnessed next nextYield)

  export
  0 exactSplitWitnessed : (before : List (ExactLetter name gamma stage)) ->
    {0 after : List (ExactLetter name gamma stage)} -> {0 s : gamma} ->
    WitnessedLetters effect (before ++ after) s ->
    (WitnessedLetters effect before s, WitnessedLetters effect after (runExactLetters effect before s))
  exactSplitWitnessed [] path = (WitnessedNil effect, path)
  exactSplitWitnessed (_ :: before) (WitnessedCons _ recover sameYield tail) = case exactSplitWitnessed before tail of
    (earlier, suffix) => (WitnessedCons effect recover sameYield earlier, suffix)

  ||| Corollary 62 on paper words: at a checked closing whose native undo
  ||| reads back as this captured stack, only the complementary word remains.
  ||| Recovery at synthetic cuts was derived by commutation, not assumed.
  export
  0 exactCancelOwner : ExactIteratorPairwise name gamma stage effect ->
    {0 actor : name} -> {word, selected, complement : List (ExactLetter name gamma stage)} -> {0 s : gamma} ->
    ExactOwnerPartition actor word selected complement -> WitnessedLetters effect word s ->
    (WitnessedLetters effect complement s,
     undoExactLetters effect selected (runExactLetters effect word s) = runExactLetters effect complement s)
  exactCancelOwner pairwise {selected} {complement} {s} partition witnessed =
    case exactGroupOwnerLast pairwise partition witnessed of
      (grouped, reorders) => case exactSplitWitnessed complement grouped of
        (earlier, suffix) => (earlier,
          trans (cong (undoExactLetters effect selected) (trans reorders (exactLettersAppend complement selected s)))
            (exactLettersRecover effect suffix))

0 exactPartitionOwned : {name, gamma : Type} -> {stage : name -> Type} ->
  {actor : name} -> {word, selected, complement : List (ExactLetter name gamma stage)} ->
  ExactOwnerPartition actor word selected complement -> (letter : ExactLetter name gamma stage) ->
  Elem letter selected -> letterOwner letter = actor
exactPartitionOwned ExactPartitionNil _ at = absurd at
exactPartitionOwned (ExactPartitionOwn own _) _ Here = own
exactPartitionOwned (ExactPartitionOwn _ tail) letter (There at) = exactPartitionOwned tail letter at
exactPartitionOwned (ExactPartitionOther _ tail) letter at = exactPartitionOwned tail letter at

||| Take an owner's genuine captured word to the common paper origin.
||| Both local recovery and exact yielded inverse agreement survive this
||| grouping; no original native cut is assumed to have this order.
export
0 exactGroupOwnerFirst : {name, gamma : Type} -> {stage : name -> Type} ->
  (effect : (actor : name) -> stage actor -> EffFn gamma) -> ExactIteratorPairwise name gamma stage effect ->
  {0 actor : name} -> {0 word, selected, complement : List (ExactLetter name gamma stage)} -> {0 s : gamma} ->
  ExactOwnerPartition actor word selected complement -> WitnessedLetters effect word s ->
  (WitnessedLetters effect (selected ++ complement) s,
   runExactLetters effect word s = runExactLetters effect (selected ++ complement) s)
exactGroupOwnerFirst effect pairwise ExactPartitionNil witnessed = (witnessed, Refl)
exactGroupOwnerFirst effect pairwise (ExactPartitionOwn _ partition) (WitnessedCons _ recovers sameYield tail) =
  case exactGroupOwnerFirst effect pairwise partition tail of
    (grouped, same) => (WitnessedCons effect recovers sameYield grouped, same)
exactGroupOwnerFirst effect pairwise (ExactPartitionOther apart partition) (WitnessedCons _ recovers sameYield tail) =
  case exactGroupOwnerFirst effect pairwise partition tail of
    (grouped, same) => case exactBubble effect pairwise
        (\letter, at, eq => apart (trans eq (exactPartitionOwned partition letter at)))
        (WitnessedCons effect recovers sameYield grouped) of
      (moved, ends) => (moved, trans same ends)
