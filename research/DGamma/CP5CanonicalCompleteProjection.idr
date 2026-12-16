module DGamma.CP5CanonicalCompleteProjection

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5CanonicalBilateralClassReadback
import DGamma.CP5CanonicalBilateralProjection
import DGamma.CP5CanonicalClassPermutation
import DGamma.CP5CanonicalDecodeReduced
import DGamma.CP5CanonicalInterleavingDecode
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalStableBirth
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalStableSlots
import DGamma.CP5CanonicalStableSupportRank
import Data.List.Elem
import DGamma.CP5CanonicalStableClassPermutation
import DGamma.CP5CanonicalPhysicalClasses
import DGamma.CP5CanonicalStableRenaming
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.Effects
import Data.List
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

public export
renamedInputClass : {name : Type} -> NameBijection name -> DecodeClass name -> DecodeClass name
renamedInputClass renaming (tag, owner) = (tag, map (renameForward renaming) owner)

private
0 inputClassInverse : {name : Type} -> (renaming : NameBijection name) -> (class : DecodeClass name) ->
  renamedInputClass renaming (fst class, map (renameBackward renaming) (snd class)) = class
inputClassInverse renaming (tag, Nothing) = Refl
inputClassInverse renaming (tag, Just actor) = cong (\n => (tag, Just n)) (renameRightInverse renaming actor)

private
0 inputClassInjective : {name : Type} -> (renaming : NameBijection name) -> (a, b : DecodeClass name) ->
  renamedInputClass renaming a = renamedInputClass renaming b -> a = b
inputClassInjective renaming (a, Nothing) (b, Nothing) same = cong (, Nothing) (cong fst same)
inputClassInjective renaming (a, Nothing) (b, Just _) Refl impossible
inputClassInjective renaming (a, Just _) (b, Nothing) Refl impossible
inputClassInjective renaming (a, Just x) (b, Just y) same = cong2 (,) (cong fst same)
  (cong Just (trans (sym (renameLeftInverse renaming x)) (trans (cong (renameBackward renaming) (justInjective (cong snd same)))
    (renameLeftInverse renaming y))))

||| Root commands are literal by the external input projection; all other
||| commands are interpreted in the shared accepted namespace.
public export
renamedInputLabel : {name, key, world, error : Type} -> {value : key -> Type} ->
  NameBijection name -> DecodeClass name -> Action name key value world error -> Action name key value world error
renamedInputLabel renaming (_, Nothing) = id
renamedInputLabel renaming (_, Just _) = renamedGuardAction renaming

public export
renamedInputLetter : {name, key, world, error : Type} -> {value : key -> Type} ->
  NameBijection name -> (DecodeClass name, Action name key value world error) -> (DecodeClass name, Action name key value world error)
renamedInputLetter renaming (class, action) = (renamedInputClass renaming class, renamedInputLabel renaming class action)

private
0 renamedSelector : {name : Type} -> (ne : DecEq name) -> (renaming : NameBijection name) -> (group, actual : DecodeClass name) ->
  classMember (classEquality @{ne}) id (renamedInputClass renaming group) (renamedInputClass renaming actual) = classMember (classEquality @{ne}) id group actual
renamedSelector ne renaming group actual with (decEq @{classEquality @{ne}} actual group)
  renamedSelector ne renaming group group | Yes Refl with (decEq @{classEquality @{ne}} (renamedInputClass renaming group) (renamedInputClass renaming group))
    renamedSelector ne renaming group group | Yes Refl | Yes _ = Refl
    renamedSelector ne renaming group group | Yes Refl | No different = void (different Refl)
  renamedSelector ne renaming group actual | No reject with (decEq @{classEquality @{ne}} (renamedInputClass renaming actual) (renamedInputClass renaming group))
    renamedSelector ne renaming group actual | No reject | Yes collision = void (reject (inputClassInjective renaming actual group collision))
    renamedSelector ne renaming group actual | No reject | No _ = Refl

private
0 mapClassWord : {g, a, b : Type} -> (eq : DecEq g) -> (classA : a -> g) -> (classB : b -> g) ->
  (rename : g -> g) -> ((x, y : g) -> rename x = rename y -> x = y) ->
  (move : a -> b) -> ((x : a) -> classB (move x) = rename (classA x)) -> (group : g) -> (letters : List a) ->
  map move (classWord eq classA group letters) = classWord eq classB (rename group) (map move letters)
mapClassWord eq classA classB rename inject move classes group [] = Refl
mapClassWord eq classA classB rename inject move classes group (head :: rest) with (decEq @{eq} (classA head) group)
  mapClassWord eq classA classB rename inject move classes group (head :: rest) | Yes selected with (decEq @{eq} (classB (move head)) (rename group))
    mapClassWord eq classA classB rename inject move classes group (head :: rest) | Yes selected | Yes _ =
      cong (move head ::) (mapClassWord eq classA classB rename inject move classes group rest)
    mapClassWord eq classA classB rename inject move classes group (head :: rest) | Yes selected | No rejected =
      void (rejected (trans (classes head) (cong rename selected)))
  mapClassWord eq classA classB rename inject move classes group (head :: rest) | No rejected with (decEq @{eq} (classB (move head)) (rename group))
    mapClassWord eq classA classB rename inject move classes group (head :: rest) | No rejected | Yes accepted =
      void (rejected (inject (classA head) group (trans (sym (classes head)) accepted)))
    mapClassWord eq classA classB rename inject move classes group (head :: rest) | No rejected | No _ =
      mapClassWord eq classA classB rename inject move classes group rest

private
0 changeClassLetter : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (renaming : NameBijection name) -> (group : DecodeClass name) ->
  (letters : List (DecodeClass name, Action name key value world error)) ->
  map (renamedInputLetter renaming) (classWord (classEquality @{ne}) fst group letters) =
  classWord (classEquality @{ne}) fst (renamedInputClass renaming group) (map (renamedInputLetter renaming) letters)
changeClassLetter {name} {key} {world} {error} {value} ne renaming group letters =
  mapClassWord (classEquality @{ne}) fst fst (renamedInputClass renaming) (inputClassInjective renaming) (renamedInputLetter renaming) visible group letters
  where
    0 visible : (letter : (DecodeClass name, Action name key value world error)) ->
      fst (renamedInputLetter renaming letter) = renamedInputClass renaming (fst letter)
    visible ((tag, owner), label) = Refl

private
0 wordReattachesClass : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (group : DecodeClass name) ->
  (letters : List (DecodeClass name, Action name key value world error)) ->
  classWord (classEquality @{ne}) fst group letters = map (group,) (map snd (classWord (classEquality @{ne}) fst group letters))
wordReattachesClass ne group [] = Refl
wordReattachesClass ne group ((actual, label) :: tail) with (decEq @{classEquality @{ne}} actual group) proof tested
  wordReattachesClass ne group ((group, label) :: tail) | Yes Refl = cong ((group, label) ::) (wordReattachesClass ne group tail)
  wordReattachesClass ne group ((actual, label) :: tail) | No _ = wordReattachesClass ne group tail

private
0 mapClassLabels : {name, key, world, error : Type} -> {value : key -> Type} ->
  (renaming : NameBijection name) -> (group : DecodeClass name) -> (labels : List (Action name key value world error)) ->
  map (renamedInputLetter renaming) (map (group,) labels) = map (renamedInputClass renaming group,) (map (renamedInputLabel renaming group) labels)
mapClassLabels renaming group [] = Refl
mapClassLabels renaming group (head :: tail) = cong ((renamedInputClass renaming group, renamedInputLabel renaming group head) ::)
  (mapClassLabels renaming group tail)

private
0 classUnrenameValidity : {name : Type} -> (renaming : NameBijection name) -> (group : DecodeClass name) ->
  ValidClass (renamedInputClass renaming group) -> ValidClass group
classUnrenameValidity renaming (tag, Nothing) valid = valid
classUnrenameValidity renaming (tag, Just actor) valid with (valid)
  classUnrenameValidity renaming (1, Just actor) valid | ChildBirthClass _ = ChildBirthClass actor
  classUnrenameValidity renaming (2, Just actor) valid | ChildRetireClass _ = ChildRetireClass actor
  classUnrenameValidity renaming (3, Just actor) valid | ChildRemoveClass _ = ChildRemoveClass actor
  classUnrenameValidity renaming (4, Just actor) valid | EpisodeActorClass _ = EpisodeActorClass actor

private
0 mapIdentity : {a : Type} -> (xs : List a) -> map (\x => x) xs = xs
mapIdentity [] = Refl
mapIdentity (x :: xs) = cong (x ::) (mapIdentity xs)

||| The two independently reduced tapes really enumerate the same complete
||| scoped occurrence alphabet, read in the accepted namespace. The proof
||| checks *all* classes, including empty classes on either side, and uses
||| no DecEq on component closures and no generated-control chronology.
export
0 pairedReducedOccurrenceProjection : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) -> (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))) ->
  (capital : NativeEpisodeInputs protocol inputs) ->
  (reductionL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (reductionR : ClosingFreeReduction name key world error value protocol ne ke right) -> (tapeMap : StableTapeRenaming inputs births) ->
  Permutation (map (renamedInputLetter (tapeNameBijection tapeMap)) (classedNativeWord ne (reducedTrace reductionL)))
    (classedNativeWord ne (reducedTrace reductionR))
pairedReducedOccurrenceProjection {name} {key} {world} {error} {value} ne ke protocol left right inputs births capital reductionL reductionR tapeMap =
  permutationFromClassWords (classEquality @{ne}) fst
    (map (renamedInputLetter (tapeNameBijection tapeMap)) (classedNativeWord ne (reducedTrace reductionL)))
    (classedNativeWord ne (reducedTrace reductionR)) everyQuery
  where
    0 labels : (want : DecodeClass name) ->
      map (renamedInputLabel (tapeNameBijection tapeMap) want) (nativeClassLabels ne want (reducedTrace reductionL)) =
      nativeClassLabels ne (renamedInputClass (tapeNameBijection tapeMap) want) (reducedTrace reductionR)
    labels want = valid want (classDecision want)
      where
        0 valid : (want : DecodeClass name) -> Dec (ValidClass want) ->
          map (renamedInputLabel (tapeNameBijection tapeMap) want) (nativeClassLabels ne want (reducedTrace reductionL)) =
          nativeClassLabels ne (renamedInputClass (tapeNameBijection tapeMap) want) (reducedTrace reductionR)
        valid _ (Yes RootInputClass) = trans (mapIdentity _) (bilateralReducedRootWord ne inputs reductionL reductionR)
        valid _ (Yes (ChildBirthClass actor)) = pairedReducedGeneratedProjection ne ke protocol left right inputs births capital reductionL reductionR
          tapeMap ChildInputBirth actor
        valid _ (Yes (ChildRetireClass actor)) = pairedReducedGeneratedProjection ne ke protocol left right inputs births capital reductionL reductionR
          tapeMap ChildInputRetire actor
        valid _ (Yes (ChildRemoveClass actor)) = pairedReducedGeneratedProjection ne ke protocol left right inputs births capital reductionL reductionR
          tapeMap ChildInputRemove actor
        valid _ (Yes (EpisodeActorClass actor)) = pairedReducedLifecycleProjection ne ke protocol left right inputs births capital reductionL reductionR tapeMap actor
        valid want (No invalid) = trans
          (cong (map (renamedInputLabel (tapeNameBijection tapeMap) want) . map snd) (dropInvalidNativeClass ne (reducedTrace reductionL) want invalid))
          (sym (cong (map snd) (dropInvalidNativeClass ne (reducedTrace reductionR) (renamedInputClass (tapeNameBijection tapeMap) want)
            (\renamed => invalid (classUnrenameValidity (tapeNameBijection tapeMap) want renamed)))))

    0 atImage : (sourceClass : DecodeClass name) ->
      classWord (classEquality @{ne}) fst (renamedInputClass (tapeNameBijection tapeMap) sourceClass)
        (map (renamedInputLetter (tapeNameBijection tapeMap)) (classedNativeWord ne (reducedTrace reductionL))) =
      classWord (classEquality @{ne}) fst (renamedInputClass (tapeNameBijection tapeMap) sourceClass) (classedNativeWord ne (reducedTrace reductionR))
    atImage sourceClass = trans (sym (changeClassLetter ne (tapeNameBijection tapeMap) sourceClass (classedNativeWord ne (reducedTrace reductionL))))
      (trans (cong (map (renamedInputLetter (tapeNameBijection tapeMap))) (wordReattachesClass ne sourceClass (classedNativeWord ne (reducedTrace reductionL))))
        (trans (mapClassLabels (tapeNameBijection tapeMap) sourceClass (nativeClassLabels ne sourceClass (reducedTrace reductionL)))
          (trans (cong (map (renamedInputClass (tapeNameBijection tapeMap) sourceClass,)) (labels sourceClass))
            (sym (wordReattachesClass ne (renamedInputClass (tapeNameBijection tapeMap) sourceClass) (classedNativeWord ne (reducedTrace reductionR)))))))

    0 everyQuery : (query : DecodeClass name) ->
      classWord (classEquality @{ne}) fst query (map (renamedInputLetter (tapeNameBijection tapeMap)) (classedNativeWord ne (reducedTrace reductionL))) =
      classWord (classEquality @{ne}) fst query (classedNativeWord ne (reducedTrace reductionR))
    everyQuery query = replace {p = \q =>
      classWord (classEquality @{ne}) fst q (map (renamedInputLetter (tapeNameBijection tapeMap)) (classedNativeWord ne (reducedTrace reductionL))) =
      classWord (classEquality @{ne}) fst q (classedNativeWord ne (reducedTrace reductionR))}
        (inputClassInverse (tapeNameBijection tapeMap) query) (atImage (fst query, map (renameBackward (tapeNameBijection tapeMap)) (snd query)))

private
0 permuteMap : {a, b : Type} -> (f : a -> b) -> {xs, ys : List a} -> Permutation xs ys -> Permutation (map f xs) (map f ys)
permuteMap f PermutationDone = PermutationDone
permuteMap f (PermutationStep turn later) = PermutationStep (swapMap f turn) (permuteMap f later)
  where
    0 swapMap : (f : a -> b) -> {xs, ys : List a} -> AdjacentSwap xs ys -> AdjacentSwap (map f xs) (map f ys)
    swapMap f SwapHere = SwapHere
    swapMap f (SwapThere turn) = SwapThere (swapMap f turn)

private
0 reversePermutationPath : {a : Type} -> {xs, ys : List a} -> Permutation xs ys -> Permutation ys xs
reversePermutationPath PermutationDone = PermutationDone
reversePermutationPath (PermutationStep swap rest) = permutationCompose (reversePermutationPath rest) (PermutationStep (reverseSwap swap) PermutationDone)
  where
    0 reverseSwap : {xs, ys : List a} -> AdjacentSwap xs ys -> AdjacentSwap ys xs
    reverseSwap SwapHere = SwapHere
    reverseSwap (SwapThere next) = SwapThere (reverseSwap next)

private
0 classesOfSlots : {name, key, world, error : Type} -> {value : key -> Type} ->
  (slots : List (GuardSlot name key world error value)) -> map fst (map classedSlot slots) = map classifySlot slots
classesOfSlots [] = Refl
classesOfSlots (head :: tail) = cong (classifySlot head ::) (classesOfSlots tail)

||| Stable copied keys are genuinely realizable from the independent LEFT
||| reduction's physical occurrence alphabet, interpreted in the shared
||| accepted namespace. The right reference's artifact is not the only
||| source of IDs; the actual left classes, with their own order, yield an
||| equivalent key inventory including every control copy and activation.
export
0 pairedReducedStableKeyInventory : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) -> (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (roster : CommonGuardRoster inputs) -> (capital : NativeEpisodeInputs protocol inputs) ->
  (reductionL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (reductionR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (tapeMap : StableTapeRenaming inputs (retainedBirthChronologies (orchestrationSlots roster))) ->
  Permutation
    (stableKeysByClass ne (stableClassPrefix ne protocol finalR (rootBirthAnchors 0 right)
      (rightChronology (retainedBirthChronologies (orchestrationSlots roster))) (transitionCount right)) []
      (map fst (map (renamedInputLetter (tapeNameBijection tapeMap)) (classedNativeWord ne (reducedTrace reductionL)))))
    (commonInputStableKeys ne protocol roster (commonGuardSlots ne roster))
pairedReducedStableKeyInventory ne ke protocol {finalR} left right inputs roster capital reductionL reductionR tapeMap =
  replace {p = Permutation _} (cong (stableKeysByClass ne prefixOf []) (classesOfSlots (commonGuardSlots ne roster)))
    (stableKeysFollowClasses ne prefixOf [] (permuteMap fst
      (permutationCompose (pairedReducedOccurrenceProjection ne ke protocol left right inputs
        (retainedBirthChronologies (orchestrationSlots roster)) capital reductionL reductionR tapeMap)
        (reversePermutationPath (permutationFromClassWords (classEquality @{ne}) fst (map classedSlot (commonGuardSlots ne roster))
          (classedNativeWord ne (reducedTrace reductionR)) (commonAlphabetRightProjection ne ke protocol right inputs roster capital reductionR))))))
  where
    0 prefixOf : DecodeClass name -> List Nat
    prefixOf = stableClassPrefix ne protocol finalR (rootBirthAnchors 0 right)
      (rightChronology (retainedBirthChronologies (orchestrationSlots roster))) (transitionCount right)

private
0 labelsNonempty : {g, a : Type} -> (eq : DecEq g) -> (group : g) -> (word : List (g, a)) ->
  Elem group (map fst word) -> Not (map snd (classWord eq fst group word) = [])
labelsNonempty eq group ((group, label) :: rest) Here with (decEq @{eq} group group)
  labelsNonempty eq group ((group, label) :: rest) Here | Yes _ = \case Refl impossible
  labelsNonempty eq group ((group, label) :: rest) Here | No disagree = void (disagree Refl)
labelsNonempty eq group ((actual, label) :: rest) (There later) with (decEq @{eq} actual group)
  labelsNonempty eq group ((actual, label) :: rest) (There later) | Yes _ = \case Refl impossible
  labelsNonempty eq group ((actual, label) :: rest) (There later) | No _ = labelsNonempty eq group rest later

private
0 renamedClasses : {name, key, world, error : Type} -> {value : key -> Type} ->
  (mapNames : NameBijection name) -> (word : List (DecodeClass name, Action name key value world error)) ->
  map (renamedInputClass mapNames) (map fst word) = map fst (map (renamedInputLetter mapNames) word)
renamedClasses mapNames [] = Refl
renamedClasses mapNames (((tag, owner), label) :: rest) = cong (renamedInputClass mapNames (tag, owner) ::) (renamedClasses mapNames rest)

||| Compute the entire semantic deck from the original source's own support
||| rows, root anchors and retained registration paths, enumerated in its
||| Lemma-72 tape order. No other source or name map is used in this function.
public export
0 nativeReducedKeys : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> (source : Transitions initial final) ->
  List (RegistrationEvent name key world error value) -> ClosingFreeReduction name key world error value protocol ne ke source -> List (List Nat)
nativeReducedKeys ne {protocol} {final} source events reduction = stableKeysByClass ne
  (stableClassPrefix ne protocol final (rootBirthAnchors 0 source) events (transitionCount source)) []
  (map fst (classedNativeWord ne (reducedTrace reduction)))

||| Both sources independently compute the same semantic tie keys, without
||| one borrowing the other's ranks, original registry order, birth ordinals,
||| root addresses, or copy numbering. Interpretation in the common namespace
||| is needed for labels, but the numeric keys themselves do not use the map.
export
0 pairedNativeRanksAndKeys : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) -> (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))) ->
  (capital : NativeEpisodeInputs protocol inputs) ->
  (reductionL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (reductionR : ClosingFreeReduction name key world error value protocol ne ke right) -> (tapeMap : StableTapeRenaming inputs births) ->
  nativeReducedKeys ne left (leftChronology births) reductionL =
  stableKeysByClass ne (stableClassPrefix ne protocol finalR (rootBirthAnchors 0 right) (rightChronology births) (transitionCount right)) []
    (map fst (map (renamedInputLetter (tapeNameBijection tapeMap)) (classedNativeWord ne (reducedTrace reductionL))))
pairedNativeRanksAndKeys {name} {key} {world} {error} {value} ne ke protocol {finalL} {finalR} left right inputs births capital reductionL reductionR tapeMap =
  trans (stableKeysRespectClassRenaming ne ne (renamedInputClass (tapeNameBijection tapeMap)) (inputClassInjective (tapeNameBijection tapeMap))
    prefixL prefixR [] (map fst word) samePrefix)
    (cong (stableKeysByClass ne prefixR []) (renamedClasses (tapeNameBijection tapeMap) word))
  where
    0 word : List (DecodeClass name, Action name key value world error)
    word = classedNativeWord ne (reducedTrace reductionL)

    0 prefixL, prefixR : DecodeClass name -> List Nat
    prefixL = stableClassPrefix ne protocol finalL (rootBirthAnchors 0 left) (leftChronology births) (transitionCount left)
    prefixR = stableClassPrefix ne protocol finalR (rootBirthAnchors 0 right) (rightChronology births) (transitionCount right)

    0 samePrefix : (group : DecodeClass name) -> Elem group (map fst word) ->
      prefixL group = prefixR (renamedInputClass (tapeNameBijection tapeMap) group)
    samePrefix (tag, owner) inWord = case classDecision (tag, owner) of
      Yes valid => pairedInhabitedNativePrefix ne ke protocol left right inputs births capital reductionL reductionR tapeMap (tag, owner) valid
        (labelsNonempty (classEquality @{ne}) (tag, owner) word inWord)
      No invalid => void (labelsNonempty (classEquality @{ne}) (tag, owner) word inWord
        (cong (map snd) (dropInvalidNativeClass ne (reducedTrace reductionL) (tag, owner) invalid)))

||| Stronger pointwise readback of the common alphabet, preserving copies
||| in each physical class. An unlabelled permutation alone would not
||| identify the correct occurrence of a repeated action.
export
0 pairedReducedClassProjection : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) -> (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))) ->
  (capital : NativeEpisodeInputs protocol inputs) ->
  (reductionL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (reductionR : ClosingFreeReduction name key world error value protocol ne ke right) -> (tapeMap : StableTapeRenaming inputs births) ->
  (query : DecodeClass name) ->
  map (renamedInputLetter (tapeNameBijection tapeMap))
    (classWord (classEquality @{ne}) fst query (classedNativeWord ne (reducedTrace reductionL))) =
  classWord (classEquality @{ne}) fst (renamedInputClass (tapeNameBijection tapeMap) query) (classedNativeWord ne (reducedTrace reductionR))
pairedReducedClassProjection {name} {key} {world} {error} {value} ne ke protocol left right inputs births capital reductionL reductionR tapeMap query =
  trans (cong (map (renamedInputLetter (tapeNameBijection tapeMap)))
      (wordReattachesClass ne query (classedNativeWord ne (reducedTrace reductionL))))
    (trans (mapClassLabels (tapeNameBijection tapeMap) query (nativeClassLabels ne query (reducedTrace reductionL)))
      (trans (cong (map (renamedInputClass (tapeNameBijection tapeMap) query,)) (labels query))
        (sym (wordReattachesClass ne (renamedInputClass (tapeNameBijection tapeMap) query) (classedNativeWord ne (reducedTrace reductionR))))))
  where
    0 labels : (want : DecodeClass name) ->
      map (renamedInputLabel (tapeNameBijection tapeMap) want) (nativeClassLabels ne want (reducedTrace reductionL)) =
      nativeClassLabels ne (renamedInputClass (tapeNameBijection tapeMap) want) (reducedTrace reductionR)
    labels want = valid want (classDecision want)
      where
        0 valid : (want : DecodeClass name) -> Dec (ValidClass want) ->
          map (renamedInputLabel (tapeNameBijection tapeMap) want) (nativeClassLabels ne want (reducedTrace reductionL)) =
          nativeClassLabels ne (renamedInputClass (tapeNameBijection tapeMap) want) (reducedTrace reductionR)
        valid _ (Yes RootInputClass) = trans (mapIdentity _) (bilateralReducedRootWord ne inputs reductionL reductionR)
        valid _ (Yes (ChildBirthClass actor)) = pairedReducedGeneratedProjection ne ke protocol left right inputs births capital reductionL reductionR
          tapeMap ChildInputBirth actor
        valid _ (Yes (ChildRetireClass actor)) = pairedReducedGeneratedProjection ne ke protocol left right inputs births capital reductionL reductionR
          tapeMap ChildInputRetire actor
        valid _ (Yes (ChildRemoveClass actor)) = pairedReducedGeneratedProjection ne ke protocol left right inputs births capital reductionL reductionR
          tapeMap ChildInputRemove actor
        valid _ (Yes (EpisodeActorClass actor)) = pairedReducedLifecycleProjection ne ke protocol left right inputs births capital reductionL reductionR tapeMap actor
        valid want (No invalid) = trans
          (cong (map (renamedInputLabel (tapeNameBijection tapeMap) want) . map snd) (dropInvalidNativeClass ne (reducedTrace reductionL) want invalid))
          (sym (cong (map snd) (dropInvalidNativeClass ne (reducedTrace reductionR) (renamedInputClass (tapeNameBijection tapeMap) want)
            (\renamed => invalid (classUnrenameValidity (tapeNameBijection tapeMap) want renamed)))))

