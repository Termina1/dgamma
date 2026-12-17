module DGamma.CP5CanonicalIndependentPresentation

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCompleteProjection
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP4SupportQuiescence
import DGamma.Metatheory
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardNormalForm
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalPhysicalClasses
import DGamma.CP5CanonicalProjectedDeterminism
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalStableBirth
import DGamma.CP5CanonicalStableChoice
import DGamma.CP5CanonicalStableKeyOrder
import DGamma.CP5CanonicalStableRenaming
import DGamma.CP5CanonicalStableSlots
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.Effects
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

private
0 permutationUnique : {a : Type} -> {xs, ys : List a} -> Permutation xs ys -> UniqueKeys xs -> UniqueKeys ys
permutationUnique PermutationDone unique = unique
permutationUnique (PermutationStep turn later) unique = permutationUnique later (uniqueSwap turn unique)
  where
    0 uniqueSwap : {xs, ys : List a} -> AdjacentSwap xs ys -> UniqueKeys xs -> UniqueKeys ys
    uniqueSwap SwapHere (UniqueCons xFresh (UniqueCons yFresh tail)) = UniqueCons (notBefore yFresh xFresh)
      (UniqueCons (xFresh . There) tail)
      where
        0 notBefore : {x, y : a} -> {rest : List a} -> Not (Elem y rest) -> Not (Elem x (y :: rest)) -> Not (Elem y (x :: rest))
        notBefore absent reject Here = reject Here
        notBefore absent reject (There member) = absent member
    uniqueSwap (SwapThere move) (UniqueCons fresh unique) = UniqueCons (\seen => fresh (unmove move seen)) (uniqueSwap move unique)
      where
        0 unmove : {x : a} -> {xs, ys : List a} -> AdjacentSwap xs ys -> Elem x ys -> Elem x xs
        unmove SwapHere Here = There Here
        unmove SwapHere (There Here) = Here
        unmove SwapHere (There (There later)) = There (There later)
        unmove (SwapThere turn) Here = Here
        unmove (SwapThere turn) (There later) = There (unmove turn later)

private
0 symProjectionPermutation : {a : Type} -> {xs, ys : List a} -> Permutation xs ys -> Permutation ys xs
symProjectionPermutation PermutationDone = PermutationDone
symProjectionPermutation (PermutationStep turn later) = permutationCompose (symProjectionPermutation later) (PermutationStep (spin turn) PermutationDone)
  where
    0 spin : {xs, ys : List a} -> AdjacentSwap xs ys -> AdjacentSwap ys xs
    spin SwapHere = SwapHere
    spin (SwapThere step) = SwapThere (spin step)

public export
0 projectedDeck : List (List Nat) -> List Nat
projectedDeck keys = map (stableSlotPriority keys) (numberSlots 0 (length keys))

private
0 projectedDeckUnique : (keys : List (List Nat)) -> UniqueKeys keys -> UniqueKeys (projectedDeck keys)
projectedDeckUnique keys unique = uniqueMapped (numberSlots 0 (length keys)) (stableSlotPriority keys) (decodeStableSlotID keys)
  (priorityIDsPresentStableKeys keys unique) (numberSlotsDistinct 0 (length keys))

private
0 liftMinimum : {valid : List Nat -> Type} -> {check : (ids : List Nat) -> Maybe (valid ids)} -> {before, after : Nat -> Nat} ->
  {pool : List Nat} -> (which : before = after) -> (word : LeastCheckedWord before valid check (allOccurrenceOrders pool)) ->
  (moved : LeastCheckedWord after valid check (allOccurrenceOrders pool) ** selectedWord moved = selectedWord word)
liftMinimum Refl word = (word ** Refl)

private
0 runAlternateEnumeration : {valid : List Nat -> Type} -> {check : (ids : List Nat) -> Maybe (valid ids)} ->
  (original, alternative : List Nat) -> UniqueKeys original -> UniqueKeys alternative -> SameVertices original alternative ->
  (first : LeastCheckedWord id valid check (allOccurrenceOrders original)) ->
  (minimum : LeastCheckedWord id valid check (allOccurrenceOrders alternative) ** selectedWord minimum = selectedWord first)
runAlternateEnumeration {valid} {check} original alternative uniqueL uniqueR same first =
  choose (occurrenceEnumerationSound original (enumerated first))
  where
    0 choose : Reorders original (selectedWord first) ->
      (minimum : LeastCheckedWord id valid check (allOccurrenceOrders alternative) ** selectedWord minimum = selectedWord first)
    choose inhabited = finish (checkedChoiceFromOne alternative (selectedWord first)
      (reorderFromDistinctVertices alternative (selectedWord first) uniqueR (reordersUnique inhabited uniqueL)
        (\vertex => (fst (reordersSameVertices inhabited vertex) . snd (same vertex), fst (same vertex) . snd (reordersSameVertices inhabited vertex))))
      (actuallyChecked first) (leastChecked id valid check (allOccurrenceOrders alternative)))
      where
        0 finish : (picked : LeastCheckedWord id valid check (allOccurrenceOrders alternative)) ->
          (minimum : LeastCheckedWord id valid check (allOccurrenceOrders alternative) ** selectedWord minimum = selectedWord first)
        finish picked = (picked ** sym (checkedChoiceIndependentOfDistinctRoster original alternative uniqueL uniqueR same first picked))

||| A second actual search over the independently enumerated semantic deck,
||| with the fixed native verifier interpreted in the shared namespace.
||| Its order is not borrowed from the first chooser.
public export
data IndependentDeckMinimum : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial : SystemState name key value world error} -> {slots : List (GuardSlot name key world error value)} -> {keys : List (List Nat)} ->
  (deck : List Nat) -> (normal : StableNativeCommonCandidate ne ke protocol initial slots keys) -> Type where
  EmptyIndependentMinimum : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
    {initial : SystemState name key value world error} -> {slots : List (GuardSlot name key world error value)} -> {keys : List (List Nat)} ->
    {normal : StableNativeCommonCandidate ne ke protocol initial slots keys} ->
    (0 emptyWord : selectedStableIDs normal = []) -> IndependentDeckMinimum [] normal
  CheckedIndependentMinimum : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
    {initial : SystemState name key value world error} -> {keys : List (List Nat)} ->
    {first : GuardSlot name key world error value} -> {rest : List (GuardSlot name key world error value)} ->
    {normal : StableNativeCommonCandidate ne ke protocol initial (first :: rest) keys} ->
    {0 empty : bindings (registry initial) = []} -> {0 table : WordCatalogEntries protocol (map slotAction (first :: rest))} ->
    {deck : List Nat} ->
    (0 picked : SelectedFromGuardSlots name key world error value ne ke protocol initial first rest empty table) ->
    (0 selectedFromThisVerifier : checkedSelection (stableNativeCandidate normal) = CommonNonemptyWord picked) ->
    (0 alternate : LeastCheckedWord id
      (\ids => LicensedGuardWord name key world error value protocol ne ke initial (guardRosterEdge ne (first :: rest)) (slotLabel first rest)
        (map (decodeStableSlotID keys) ids))
      (\ids => checkLicensedGuardCandidate ne ke protocol initial empty (guardRosterEdge ne (first :: rest)) (slotLabel first rest)
        (catalogueAtID protocol first rest table) (map (decodeStableSlotID keys) ids))
      (allOccurrenceOrders deck)) -> (0 exact : selectedWord alternate = selectedStableIDs normal) -> IndependentDeckMinimum deck normal

export
0 independentMinimumForKeyPermutation : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial : SystemState name key value world error} -> {slots : List (GuardSlot name key world error value)} -> {keys : List (List Nat)} ->
  (normal : StableNativeCommonCandidate ne ke protocol initial slots keys) -> (alternateKeys : List (List Nat)) ->
  Permutation alternateKeys keys -> IndependentDeckMinimum (projectedDeck alternateKeys) normal
independentMinimumForKeyPermutation {slots = []} {keys} normal alternateKeys permutation = read (checkedSelection (stableNativeCandidate normal)) Refl
  where
    0 emptyLength : {a : Type} -> (items : List a) -> length items = 0 -> items = []
    emptyLength [] _ = Refl
    emptyLength (_ :: _) Refl impossible

    0 lengthPreserved : {a : Type} -> {xs, ys : List a} -> Permutation xs ys -> length xs = length ys
    lengthPreserved PermutationDone = Refl
    lengthPreserved (PermutationStep step more) = trans (swapLength step) (lengthPreserved more)
      where
        0 swapLength : {xs, ys : List a} -> AdjacentSwap xs ys -> length xs = length ys
        swapLength SwapHere = Refl
        swapLength (SwapThere later) = cong S (swapLength later)

    0 read : (pick : CommonCheckedWord ne ke protocol initial []) -> checkedSelection (stableNativeCandidate normal) = pick ->
      IndependentDeckMinimum (projectedDeck alternateKeys) normal
    read (CommonEmptyWord _ _) exact = replace {p = \deck => IndependentDeckMinimum deck normal}
      (cong projectedDeck (sym (emptyLength alternateKeys (trans (lengthPreserved permutation) (semanticSlotCount normal)))))
      (EmptyIndependentMinimum (cong (map (stableSlotPriority keys) . checkedSelectionIDs) exact))
independentMinimumForKeyPermutation {name} {key} {world} {error} {value} {ne} {ke} {protocol} {initial} {slots = first :: rest} {keys} normal alternateKeys permutation =
  read (checkedSelection (stableNativeCandidate normal)) Refl
  where
    0 alternateUnique : UniqueKeys alternateKeys
    alternateUnique = permutationUnique (symProjectionPermutation permutation) (semanticSlotsDistinct normal)

    0 sourceUnique : UniqueKeys (projectedStableDomain normal)
    sourceUnique = uniqueMapped (numberSlots 0 (length (first :: rest))) (stableSlotPriority keys) (decodeStableSlotID keys) (stableIDWitness normal)
      (numberSlotsDistinct 0 (length (first :: rest)))

    0 sameDomain : SameVertices (projectedStableDomain normal) (projectedDeck alternateKeys)
    sameDomain = replace {p = \n => SameVertices (map (stableSlotPriority keys) (numberSlots 0 n)) (projectedDeck alternateKeys)}
      (semanticSlotCount normal) (stableAlphabetsFromKeyPermutation keys alternateKeys (symProjectionPermutation permutation))

    0 read : (pick : CommonCheckedWord ne ke protocol initial (first :: rest)) -> checkedSelection (stableNativeCandidate normal) = pick ->
      IndependentDeckMinimum (projectedDeck alternateKeys) normal
    read (CommonNonemptyWord selected) exact = case liftMinimum {pool = numberSlots 0 (length (first :: rest))}
        (trans (sym (cong checkedSelectionRanking exact)) (selectedUsesSemanticPriority normal)) (selectedFromSlots selected) of
      (ranked ** rankRead) => case liftSelectedToStableIDs (numberSlots 0 (length (first :: rest)))
          (stableSlotPriority keys) (decodeStableSlotID keys) (stableIDWitness normal) ranked of
        (stable ** idsRead) => case runAlternateEnumeration (projectedStableDomain normal) (projectedDeck alternateKeys)
            sourceUnique (projectedDeckUnique alternateKeys alternateUnique) sameDomain stable of
          (alternate ** agrees) => CheckedIndependentMinimum selected exact alternate
            (trans agrees (trans idsRead (trans (cong (map (stableSlotPriority keys)) rankRead)
              (sym (cong (map (stableSlotPriority keys) . checkedSelectionIDs) exact)))))

||| Unconditional native Part (1) with a separately sourced search.
||| Both reductions are computed. The left deck reads its own ranks, rooted
||| addresses, and occurrence copies, and is exhaustively searched against
||| the fixed interpreted inputs. The result also compares against every
||| presentation of those fixed cell and precedence projections. The accepted
||| map is used in the proof of
||| equality, not in computing the left numeric priorities.
export
0 nativeTheorem73Part1BothPresentations : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) -> (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  NativeEpisodeInputs protocol inputs ->
  (roster : CommonGuardRoster inputs **
    leftReduction : ClosingFreeReduction name key world error value protocol ne ke left **
    tapeMap : StableTapeRenaming inputs (retainedBirthChronologies (orchestrationSlots roster)) **
    selected : DeterministicNativeNormalForm ne ke protocol initial (commonGuardSlots ne roster)
      (commonInputStableKeys ne protocol roster (commonGuardSlots ne roster)) **
    IndependentDeckMinimum (projectedDeck (nativeReducedKeys ne left (leftChronology (retainedBirthChronologies (orchestrationSlots roster))) leftReduction)) (normalForm selected))
nativeTheorem73Part1BothPresentations {name} {key} {world} {error} {value} ne ke protocol initial left right inputs premises =
  prepare (commonGuardRoster ne ke protocol left right inputs premises)
    (deleteAllClosingEpisodesSpike ne ke protocol left (MkCanonicalizationPremises (nativeLeftReplay premises)))
    (deleteAllClosingEpisodesSpike ne ke protocol right (MkCanonicalizationPremises (nativeRightReplay premises)))
  where
    0 prepare : (roster : CommonGuardRoster inputs) ->
      (reductionL : ClosingFreeReduction name key world error value protocol ne ke left) ->
      ClosingFreeReduction name key world error value protocol ne ke right ->
      (roster : CommonGuardRoster inputs ** leftReduction : ClosingFreeReduction name key world error value protocol ne ke left **
        tapeMap : StableTapeRenaming inputs (retainedBirthChronologies (orchestrationSlots roster)) **
        selected : DeterministicNativeNormalForm ne ke protocol initial (commonGuardSlots ne roster)
          (commonInputStableKeys ne protocol roster (commonGuardSlots ne roster)) **
        IndependentDeckMinimum (projectedDeck (nativeReducedKeys ne left (leftChronology (retainedBirthChronologies (orchestrationSlots roster))) leftReduction)) (normalForm selected))
    prepare roster reductionL reductionR =
      seal (nativeStableTapeRenaming ne ke left right inputs (retainedBirthChronologies (orchestrationSlots roster))
        (nativeLeftUnique premises) (nativeRightUnique premises))
        (normalizeStableReferenceReduction ne ke protocol initial right inputs roster premises reductionR)
      where
        0 keyInventory : (map : StableTapeRenaming inputs (retainedBirthChronologies (orchestrationSlots roster))) ->
          Permutation (nativeReducedKeys ne left (leftChronology (retainedBirthChronologies (orchestrationSlots roster))) reductionL)
            (commonInputStableKeys ne protocol roster (commonGuardSlots ne roster))
        keyInventory map = replace {p = \keys => Permutation keys (commonInputStableKeys ne protocol roster (commonGuardSlots ne roster))}
          (sym (pairedNativeRanksAndKeys ne ke protocol left right inputs (retainedBirthChronologies (orchestrationSlots roster)) premises reductionL reductionR map))
          (pairedReducedStableKeyInventory ne ke protocol left right inputs roster premises reductionL reductionR map)

        0 seal : (map : StableTapeRenaming inputs (retainedBirthChronologies (orchestrationSlots roster))) ->
          (plan : StableNativeCommonCandidate ne ke protocol initial (commonGuardSlots ne roster)
            (commonInputStableKeys ne protocol roster (commonGuardSlots ne roster))) ->
          (roster : CommonGuardRoster inputs ** leftReduction : ClosingFreeReduction name key world error value protocol ne ke left **
            tapeMap : StableTapeRenaming inputs (retainedBirthChronologies (orchestrationSlots roster)) **
            selected : DeterministicNativeNormalForm ne ke protocol initial (commonGuardSlots ne roster)
              (commonInputStableKeys ne protocol roster (commonGuardSlots ne roster)) **
            IndependentDeckMinimum (projectedDeck (nativeReducedKeys ne left (leftChronology (retainedBirthChronologies (orchestrationSlots roster))) leftReduction)) (normalForm selected))
        seal map plan = (roster ** reductionL ** map ** certifyProjectedNormalForm ne ke protocol initial plan ** independentMinimumForKeyPermutation plan
          (nativeReducedKeys ne left (leftChronology (retainedBirthChronologies (orchestrationSlots roster))) reductionL) (keyInventory map))

||| Equality covers the entire actually reached native action word, not just
||| the abstract key lists. Both witnesses start from the same initial state
||| and interpret names in the shared accepted namespace.
export
0 independentNativeNormalWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial : SystemState name key value world error} -> {slots : List (GuardSlot name key world error value)} -> {keys : List (List Nat)} ->
  {deck : List Nat} -> {normal : StableNativeCommonCandidate ne ke protocol initial slots keys} ->
  IndependentDeckMinimum deck normal ->
  (actual : CertifiedActionTrace name key world error value ne ke initial **
    allNativeActions (certifiedTrace actual) = allNativeActions (certifiedTrace (checkedCommonExecution (checkedSelection (stableNativeCandidate normal)))))
independentNativeNormalWord {name} {key} {world} {error} {value} {ne} {ke} {protocol} {initial} {normal} (EmptyIndependentMinimum exact) =
  (MkCertifiedActionTrace initial NoTransitions TraceComponentsTotalEnd **
    justWordInjective _ _ (trans (sym (cong (map (map DPair.fst . projectedStableSlotAt normal)) exact)) (selectedStableIDsReadback normal)))
independentNativeNormalWord {name} {key} {world} {error} {value} {ne} {ke} {protocol} {initial} {keys} {deck} {normal}
    {slots = first :: rest} (CheckedIndependentMinimum {empty} {table} picked interpreted alternate exact) =
  (wordExecution (checkedWordRun (nativeGuardWord (selectedWitness alternate))) ** justWordInjective _ _
    (trans (cong (map Just) (canonicalActionsMatch (wordEvidence (checkedWordRun (nativeGuardWord (selectedWitness alternate))))))
    (trans (sym (interprets (selectedWord alternate)))
      (trans (cong (map (map DPair.fst . projectedStableSlotAt normal)) exact) (selectedStableIDsReadback normal)))))
  where
    0 interprets : (ids : List Nat) -> map (map DPair.fst . projectedStableSlotAt normal) ids = map Just (map (slotLabel first rest) (map (decodeStableSlotID keys) ids))
    interprets [] = Refl
    interprets (i :: ids) = cong2 (::)
      (nonemptyStableSlotLabel (checkedSelection (stableNativeCandidate normal)) (decodeStableSlotID keys i)) (interprets ids)
