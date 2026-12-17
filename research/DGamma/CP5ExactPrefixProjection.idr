module DGamma.CP5ExactPrefixProjection

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactPhysicalInventory
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5GuardLegalIndependent
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61PrefixPlan
import DGamma.CP5L3R47ActiveAtLookup
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R63QuietLetterAt
import DGamma.CP5L3R63ReadQuietLetter
import DGamma.Effects
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
keepExactOwners : {name, gamma : Type} -> {0 stage : name -> Type} ->
  (name -> Bool) -> List (ExactLetter name gamma stage) -> List (ExactLetter name gamma stage)
keepExactOwners keep = filter (keep . letterOwner)

public export
dropExactOwners : {name, gamma : Type} -> {0 stage : name -> Type} ->
  (name -> Bool) -> List (ExactLetter name gamma stage) -> List (ExactLetter name gamma stage)
dropExactOwners keep = filter (not . keep . letterOwner)

0 keptMaskMember : {name, gamma : Type} -> {stage : name -> Type} ->
  (keep : name -> Bool) -> (word : List (ExactLetter name gamma stage)) -> {letter : ExactLetter name gamma stage} ->
  Elem letter (keepExactOwners keep word) -> keep (letterOwner letter) = True
keptMaskMember keep [] none = void (uninhabited none)
keptMaskMember keep (head :: rest) member with (keep (letterOwner head)) proof bit
  keptMaskMember keep (head :: rest) Here | True = bit
  keptMaskMember keep (head :: rest) (There later) | True = keptMaskMember keep rest later
  keptMaskMember keep (head :: rest) member | False = keptMaskMember keep rest member

||| Factor the actually captured prefix into whole retained-owner subwords
||| followed by temporary owners. The two sides of the mask cannot share
||| an owner. (18) and (19) preserve the witnesses during the factoring.
export
0 exactGroupMask : {name, gamma : Type} -> {stage : name -> Type} ->
  (effect : (actor : name) -> stage actor -> EffFn gamma) -> ExactIteratorPairwise name gamma stage effect ->
  (keep : name -> Bool) -> (word : List (ExactLetter name gamma stage)) -> {0 initial : gamma} ->
  WitnessedLetters effect word initial ->
  (WitnessedLetters effect (keepExactOwners keep word ++ dropExactOwners keep word) initial,
   runExactLetters effect word initial = runExactLetters effect (keepExactOwners keep word ++ dropExactOwners keep word) initial)
exactGroupMask effect laws keep [] path = (path, Refl)
exactGroupMask effect laws keep (head :: rest) (WitnessedCons _ recovers sameYield path) with (keep (letterOwner head)) proof bit
  exactGroupMask effect laws keep (head :: rest) (WitnessedCons _ recovers sameYield path) | True =
    case exactGroupMask effect laws keep rest path of
      (factored, reads) => (WitnessedCons effect recovers sameYield factored, reads)
  exactGroupMask effect laws keep (head :: rest) (WitnessedCons _ recovers sameYield path) | False =
    case exactGroupMask effect laws keep rest path of
      (factored, reads) => case exactBubble effect laws
        (\letter, member, same => uninhabited (trans (sym bit) (trans (cong keep same) (keptMaskMember keep rest member))))
        (WitnessedCons effect recovers sameYield factored) of
          (ordered, last) => (ordered, trans reads last)

0 droppedMaskMember : {name, gamma : Type} -> {stage : name -> Type} ->
  (keep : name -> Bool) -> (word : List (ExactLetter name gamma stage)) -> {letter : ExactLetter name gamma stage} ->
  Elem letter (dropExactOwners keep word) -> keep (letterOwner letter) = False
droppedMaskMember keep [] none = void (uninhabited none)
droppedMaskMember keep (head :: rest) member with (keep (letterOwner head)) proof bit
  droppedMaskMember keep (head :: rest) member | True = droppedMaskMember keep rest member
  droppedMaskMember keep (head :: rest) Here | False = bit
  droppedMaskMember keep (head :: rest) (There later) | False = droppedMaskMember keep rest later

0 wordOfForeignOwners : {name, gamma : Type} -> {stage : name -> Type} ->
  (effect : (actor : name) -> stage actor -> EffFn gamma) -> ExactIteratorPairwise name gamma stage effect ->
  (actor : name) -> (stageHere : stage actor) ->
  (removed : List (ExactLetter name gamma stage)) ->
  ((letter : ExactLetter name gamma stage) -> Elem letter removed -> Not (actor = letterOwner letter)) ->
  (g, probe : gamma) ->
  (fst (effect actor stageHere (runExactLetters effect removed g)) = runExactLetters effect removed (fst (effect actor stageHere g)),
   snd (effect actor stageHere (runExactLetters effect removed g)) probe = snd (effect actor stageHere g) probe)
wordOfForeignOwners effect _ actor stageHere [] _ g probe = (Refl, Refl)
wordOfForeignOwners effect laws actor stageHere (MkExactLetter owner current before :: tail) apart g probe =
  case wordOfForeignOwners effect laws actor stageHere tail (\letter, member => apart letter (There member))
      (fst (effect owner current g)) probe of
    (move, yields) =>
      (trans move (cong (runExactLetters effect tail) (sym (exactWordCommute laws actor owner
        (apart (MkExactLetter owner current before) Here) (ExactForward stageHere) (ExactForward current) g))),
       trans yields (exactStageStable laws actor owner (apart (MkExactLetter owner current before) Here) stageHere (ExactForward current) g probe))

||| A retained native head may be checked against a different ambient
||| input. Its paper forward transports through the temporary-owner word,
||| and its paper inverse is unchanged at any probe, by full (18)–(19).
export
0 exactRetainedStageAcrossMask : {name, gamma : Type} -> {stage : name -> Type} ->
  (effect : (actor : name) -> stage actor -> EffFn gamma) -> ExactIteratorPairwise name gamma stage effect ->
  (keep : name -> Bool) -> (original : List (ExactLetter name gamma stage)) ->
  (actor : name) -> keep actor = True -> (current : stage actor) -> (g, probe : gamma) ->
  (fst (effect actor current (runExactLetters effect (dropExactOwners keep original) g)) =
    runExactLetters effect (dropExactOwners keep original) (fst (effect actor current g)),
   snd (effect actor current (runExactLetters effect (dropExactOwners keep original) g)) probe = snd (effect actor current g) probe)
exactRetainedStageAcrossMask effect laws keep original actor retained current g probe =
  wordOfForeignOwners effect laws actor current (dropExactOwners keep original)
    (\letter, member, same => uninhabited (trans (sym retained) (trans (cong keep same) (droppedMaskMember keep original member)))) g probe

||| Read the unprojected physical prefix as a projected prefix followed
||| only by its temporarily installed owners. Supplying the kept-word
||| interpretation at the projected cut is the induction invariant of
||| seed construction, not a match of its effects with the source cut.
export
0 exactMaskedOrbit : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, cut, last, projected : SystemState name key value world error} ->
  {whole : Transitions first last} -> {0 physical : Transitions first cut} -> {letters : List (L3R61Forward whole)} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> ExactIteratorPairwise name gamma stage effect ->
  (keep : name -> Bool) -> L3R61PrefixPlan ne ke whole physical letters ->
  runExactLetters effect (keepExactOwners keep (map (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model)) letters))
    (encodePhysical model first) = encodePhysical model projected ->
  encodePhysical model cut = runExactLetters effect
    (dropExactOwners keep (map (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model)) letters)) (encodePhysical model projected)
exactMaskedOrbit {first} {stage} {effect} {projected} {letters} model laws keep plan retained =
  applyMask (map (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model)) letters)
    (fst (exactFoldPhysicalPrefix model laws plan)) (snd (exactFoldPhysicalPrefix model laws plan)) retained
  where
    0 applyMask : (word : List (ExactLetter name gamma stage)) -> WitnessedLetters effect word (encodePhysical model first) ->
      runExactLetters effect word (encodePhysical model first) = encodePhysical model cut ->
      runExactLetters effect (keepExactOwners keep word) (encodePhysical model first) = encodePhysical model projected ->
      encodePhysical model cut = runExactLetters effect (dropExactOwners keep word) (encodePhysical model projected)
    applyMask word witnessed reads kept = case exactGroupMask effect laws keep word witnessed of
      (_, regrouped) => trans (sym reads) (trans regrouped (trans
        (exactLettersAppend effect (keepExactOwners keep word) (dropExactOwners keep word) (encodePhysical model first))
        (cong (runExactLetters effect (dropExactOwners keep word)) kept)))

0 temporarilyInstalledFrame : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> (obs : ExactPhysicalObservation model) ->
  (keep : name -> Bool) -> (word : List (L3R61Forward whole)) -> (actor : name) -> keep actor = True -> (s : gamma) ->
  bindings (effectTables (observePhysical obs (runExactLetters effect
    (dropExactOwners keep (map (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model)) word)) s)) actor) =
  bindings (effectTables (observePhysical obs s) actor)
temporarilyInstalledFrame model obs keep [] _ _ _ = Refl
temporarilyInstalledFrame {stage} {effect} model obs keep (head :: tail) actor keepActor s with (keep (forwardActor head)) proof bit
  temporarilyInstalledFrame model obs keep (head :: tail) actor keepActor s | True =
    temporarilyInstalledFrame model obs keep tail actor keepActor s
  temporarilyInstalledFrame {stage} {effect} model obs keep (head :: tail) actor keepActor s | False =
    trans (temporarilyInstalledFrame model obs keep tail actor keepActor
      (letterForward effect (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model) head) s))
      (observeForeignForward obs head actor
        (\same => uninhabited (trans (sym keepActor) (trans (sym (cong keep same)) bit))) s)

||| Every retained owned row already agrees on the two actual cuts, even
||| if their ambient values differ because a temporary episode is live.
export
0 exactMaskedRows : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, cut, last, projected : SystemState name key value world error} ->
  {whole : Transitions first last} -> {0 physical : Transitions first cut} -> {letters : List (L3R61Forward whole)} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> (obs : ExactPhysicalObservation model) ->
  ExactIteratorPairwise name gamma stage effect -> (keep : name -> Bool) -> L3R61PrefixPlan ne ke whole physical letters ->
  GuardLegalCut ne ke whole cut -> GuardLegalCut ne ke whole projected ->
  runExactLetters effect (keepExactOwners keep (map (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model)) letters))
    (encodePhysical model first) = encodePhysical model projected ->
  (actor : name) -> keep actor = True ->
  bindings (effectTables (projectEffectState @{ne} cut) actor) = bindings (effectTables (projectEffectState @{ne} projected) actor)
exactMaskedRows {letters} {projected} model obs laws keep plan actual replay retained actor kept =
  trans (tablesExact (observeReached obs actual) actor)
    (trans (cong (\g => bindings (effectTables (observePhysical obs g) actor))
      (exactMaskedOrbit model laws keep plan retained))
      (trans (temporarilyInstalledFrame model obs keep letters actor kept (encodePhysical model projected))
        (sym (tablesExact (observeReached obs replay) actor))))

export
0 sameMaskOnWord : {name, gamma : Type} -> {stage : name -> Type} ->
  (old, new : name -> Bool) -> (word : List (ExactLetter name gamma stage)) ->
  ((letter : ExactLetter name gamma stage) -> Elem letter word -> old (letterOwner letter) = new (letterOwner letter)) ->
  keepExactOwners old word = keepExactOwners new word
sameMaskOnWord old new [] _ = Refl
sameMaskOnWord old new (head :: tail) same with (old (letterOwner head)) proof kept
  sameMaskOnWord old new (head :: tail) same | True =
    rewrite sym (trans (sym kept) (same head Here)) in cong (head ::) (sameMaskOnWord old new tail (\l, later => same l (There later)))
  sameMaskOnWord old new (head :: tail) same | False =
    rewrite sym (trans (sym kept) (same head Here)) in sameMaskOnWord old new tail (\l, later => same l (There later))

0 maskSnoc : {name, gamma : Type} -> {stage : name -> Type} ->
  (keep : name -> Bool) -> (word : List (ExactLetter name gamma stage)) -> (next : ExactLetter name gamma stage) ->
  keepExactOwners keep (word ++ [next]) = keepExactOwners keep word ++ keepExactOwners keep [next]
maskSnoc keep [] next = Refl
maskSnoc keep (head :: tail) next with (keep (letterOwner head))
  maskSnoc keep (head :: tail) next | True = cong (head ::) (maskSnoc keep tail next)
  maskSnoc keep (head :: tail) next | False = maskSnoc keep tail next

parameters {name, gamma : Type} {stage : name -> Type}
           (effect : (actor : name) -> stage actor -> EffFn gamma)
  ||| One checked retained advance extends the kept paper word. Only its
  ||| application at the actually checked projected cut is used here.
  export
  0 exactMaskAdvanceKeep : (keep, after : name -> Bool) ->
    (word : List (ExactLetter name gamma stage)) -> (next : ExactLetter name gamma stage) ->
    ((letter : ExactLetter name gamma stage) -> Elem letter word -> keep (letterOwner letter) = after (letterOwner letter)) ->
    after (letterOwner next) = True -> (start, projected, projectedNext : gamma) ->
    runExactLetters effect (keepExactOwners keep word) start = projected -> letterForward effect next projected = projectedNext ->
    runExactLetters effect (keepExactOwners after (word ++ [next])) start = projectedNext
  exactMaskAdvanceKeep keep after word next stable stays start projected projectedNext reads fired =
    trans (cong (\w => runExactLetters effect w start) (maskSnoc after word next))
      (trans (exactLettersAppend effect (keepExactOwners after word) (keepExactOwners after [next]) start)
        (trans (cong (\w => runExactLetters effect w (runExactLetters effect (keepExactOwners after word) start)) (one after next stays))
          (trans (cong (letterForward effect next) (trans
            (cong (\w => runExactLetters effect w start) (sym (sameMaskOnWord keep after word stable))) reads)) fired)))
    where
      0 one : (k : name -> Bool) -> (n : ExactLetter name gamma stage) -> k (letterOwner n) = True -> keepExactOwners k [n] = [n]
      one k n yes = rewrite yes in Refl

  ||| A successful discarded head contributes nothing to the projected
  ||| word. This is a paper filter, not an inverse replay at a native cut.
  export
  0 exactMaskAdvanceDrop : (keep, after : name -> Bool) ->
    (word : List (ExactLetter name gamma stage)) -> (next : ExactLetter name gamma stage) ->
    ((letter : ExactLetter name gamma stage) -> Elem letter word -> keep (letterOwner letter) = after (letterOwner letter)) ->
    after (letterOwner next) = False -> (start, projected : gamma) ->
    runExactLetters effect (keepExactOwners keep word) start = projected ->
    runExactLetters effect (keepExactOwners after (word ++ [next])) start = projected
  exactMaskAdvanceDrop keep after word next stable dropped start projected reads =
    trans (cong (\w => runExactLetters effect w start) (maskSnoc after word next))
      (trans (exactLettersAppend effect (keepExactOwners after word) (keepExactOwners after [next]) start)
        (trans (cong (\w => runExactLetters effect w (runExactLetters effect (keepExactOwners after word) start)) (none after next dropped))
          (trans (cong (\w => runExactLetters effect w start) (sym (sameMaskOnWord keep after word stable))) reads)))
    where
      0 none : (k : name -> Bool) -> (n : ExactLetter name gamma stage) -> k (letterOwner n) = False -> keepExactOwners k [n] = []
      none k n no = rewrite no in Refl

0 maskUnloadingOwner : {name, gamma : Type} -> {stage : name -> Type} ->
  (keep : name -> Bool) -> {actor : name} -> keep actor = False ->
  {word, selected, complement : List (ExactLetter name gamma stage)} -> ExactOwnerPartition actor word selected complement ->
  keepExactOwners keep word = keepExactOwners keep complement
maskUnloadingOwner keep discarded ExactPartitionNil = Refl
maskUnloadingOwner keep discarded (ExactPartitionOwn own tail) =
  rewrite trans (cong keep own) discarded in maskUnloadingOwner keep discarded tail
maskUnloadingOwner keep discarded (ExactPartitionOther {head} apart tail) with (keep (letterOwner head))
  maskUnloadingOwner keep discarded (ExactPartitionOther {head} apart tail) | True = cong (head ::) (maskUnloadingOwner keep discarded tail)
  maskUnloadingOwner keep discarded (ExactPartitionOther {head} apart tail) | False = maskUnloadingOwner keep discarded tail

||| Dropping an actual unload leaves the kept prefix invariant: every
||| member of its certified erased subword is masked out already.
export
0 exactMaskDropClose : {name, gamma : Type} -> {stage : name -> Type} ->
  (effect : (actor : name) -> stage actor -> EffFn gamma) ->
  (keep, after : name -> Bool) -> {actor : name} -> keep actor = False ->
  {word, selected, complement : List (ExactLetter name gamma stage)} -> ExactOwnerPartition actor word selected complement ->
  ((letter : ExactLetter name gamma stage) -> Elem letter complement -> keep (letterOwner letter) = after (letterOwner letter)) ->
  (start, projected : gamma) -> runExactLetters effect (keepExactOwners keep word) start = projected ->
  runExactLetters effect (keepExactOwners after complement) start = projected
exactMaskDropClose effect keep after discarded {complement} partitioned stable start projected reads =
  trans (cong (\w => runExactLetters effect w start) (sym (sameMaskOnWord keep after complement stable)))
    (trans (cong (\w => runExactLetters effect w start) (sym (maskUnloadingOwner keep discarded partitioned))) reads)

||| A control move or a change of designation on an empty own subword
||| has no paper effect on this induction invariant.
export
0 exactMaskFrame : {name, gamma : Type} -> {stage : name -> Type} ->
  (effect : (actor : name) -> stage actor -> EffFn gamma) ->
  (keep, after : name -> Bool) -> (word : List (ExactLetter name gamma stage)) ->
  ((letter : ExactLetter name gamma stage) -> Elem letter word -> keep (letterOwner letter) = after (letterOwner letter)) ->
  (start, projected, projectedNext : gamma) -> runExactLetters effect (keepExactOwners keep word) start = projected ->
  projected = projectedNext -> runExactLetters effect (keepExactOwners after word) start = projectedNext
exactMaskFrame effect keep after word stable start projected projectedNext reads frame =
  trans (cong (\w => runExactLetters effect w start) (sym (sameMaskOnWord keep after word stable))) (trans reads frame)

0 noTemporaryQuietLetters : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} -> {stage : name -> Type} ->
  (encode : SystemState name key value world error -> gamma) -> (stageAt : (label : L3R61Forward whole) -> stage (forwardActor label)) ->
  (keep : name -> Bool) -> (letters : List (L3R61Forward whole)) ->
  ((label : L3R61Forward whole) -> Elem label letters -> keep (forwardActor label) = True) ->
  keepExactOwners keep (map (exactPhysicalLetter {stage} encode stageAt) letters) = map (exactPhysicalLetter {stage} encode stageAt) letters
noTemporaryQuietLetters encode stageAt keep [] _ = Refl
noTemporaryQuietLetters encode stageAt keep (head :: tail) all = rewrite all head Here in
  cong (exactPhysicalLetter encode stageAt head ::) (noTemporaryQuietLetters encode stageAt keep tail (\label, later => all label (There later)))

||| At quiescence the right-hand filtered prefix is the *whole normalized
||| word*: all temporary subwords already closed. The actual projected
||| seed therefore has exact original effects, without any ambient premise.
export
0 exactMaskedEndpoint : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last, projected : SystemState name key value world error} ->
  {whole : Transitions first last} -> {letters : List (L3R61Forward whole)} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> (obs : ExactPhysicalObservation model) ->
  ExactIteratorPairwise name gamma stage effect -> L3R62Inventory ne ke whole whole letters ->
  quiet @{ne} @{ke} last = True -> GuardLegalCut ne ke whole last -> GuardLegalCut ne ke whole projected ->
  runExactLetters effect (keepExactOwners (\n => supportedActiveAt @{ne} n last)
    (map (exactPhysicalLetter {stage} (encodePhysical model) (stageAtPhysical model)) letters)) (encodePhysical model first) =
    encodePhysical model projected -> EffectStateRelated ke (projectEffectState @{ne} last) (projectEffectState @{ne} projected)
exactMaskedEndpoint {ne} {ke} {first} {last} {letters} {stage} {effect} model obs laws inventory quietEnd actual replay projected =
  let 0 eraseMask = noTemporaryQuietLetters (encodePhysical model) (stageAtPhysical model)
        (\n => supportedActiveAt @{ne} n last) letters activeAtLetter
      0 same = trans (sym (snd (exactFoldPhysicalPrefix model laws (prefixPlan inventory))))
        (trans (sym (cong (\word => runExactLetters effect word (encodePhysical model first)) eraseMask)) projected)
      0 left = observeReached obs actual
      0 right = observeReached obs replay in
    MkEffectStateRelated (trans (ambientExact left) (trans (cong (effectAmbient . observePhysical obs) same) (sym (ambientExact right))))
      (\actor => trans (tablesExact left actor) (trans (cong (\g => bindings (effectTables (observePhysical obs g) actor)) same) (sym (tablesExact right actor))))
  where
    0 activeAtLetter : (label : L3R61Forward whole) -> Elem label letters -> supportedActiveAt @{ne} (forwardActor label) last = True
    activeAtLetter label member = case l3r63ReadQuietLetter ne ke label quietEnd member inventory of
      seen => l3r47ActiveAtLookup ne last (forwardActor label) (MkFiber (quietComponent seen) (quietParent seen)
        (quietBit seen) (quietTable seen) (Active (quietUndo seen) (quietView seen))) (quietLookup seen)
