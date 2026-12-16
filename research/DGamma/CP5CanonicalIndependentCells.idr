module DGamma.CP5CanonicalIndependentCells

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalBilateralClassReadback
import DGamma.CP5CanonicalClassAlphabet
import DGamma.CP5CanonicalCompleteProjection
import DGamma.CP5CanonicalDecodeReduced
import DGamma.CP5CanonicalIndependentInventory
import DGamma.CP5CanonicalInterleavingDecode
import DGamma.CP5CanonicalLogicalSites
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalPhysicalClasses
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalReverseInputs
import DGamma.CP5CanonicalStableBirth
import DGamma.CP5CanonicalStableKeyOrder
import DGamma.CP5CanonicalStableRenaming
import DGamma.CP5CanonicalStableSlots
import DGamma.CP5CanonicalStableSupportRank
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.Effects
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

private
0 inputClassInjective : {name : Type} -> (chi : NameBijection name) ->
  (a, b : DecodeClass name) -> renamedInputClass chi a = renamedInputClass chi b -> a = b
inputClassInjective chi (a, Nothing) (b, Nothing) same = cong (, Nothing) (cong fst same)
inputClassInjective chi (a, Nothing) (b, Just _) Refl impossible
inputClassInjective chi (a, Just _) (b, Nothing) Refl impossible
inputClassInjective chi (a, Just x) (b, Just y) same = cong2 (,) (cong fst same) (cong Just
  (trans (sym (renameLeftInverse chi x)) (trans (cong (renameBackward chi) (justInjective (cong snd same))) (renameLeftInverse chi y))))

||| Equality of all class words between two independently built guard
||| rosters. It holds before either verifier is run. Native class readback
||| goes via the *two* actual Lemma-72 tapes, not a renumbered right roster.
export
0 independentRosterClassWords : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (rosterL : CommonGuardRoster (reverseOrchestrationInputs inputs)) -> (rosterR : CommonGuardRoster inputs) ->
  (redL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (redR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (tapeMap : StableTapeRenaming inputs (retainedBirthChronologies (orchestrationSlots rosterR))) ->
  (group : DecodeClass name) ->
  map (renamedInputLetter (tapeNameBijection tapeMap))
    (classWord (classEquality @{ne}) fst group (map classedSlot (commonGuardSlots ne rosterL))) =
  classWord (classEquality @{ne}) fst (renamedInputClass (tapeNameBijection tapeMap) group)
    (map classedSlot (commonGuardSlots ne rosterR))
independentRosterClassWords ne ke protocol left right inputs cap rosterL rosterR redL redR tapeMap group =
  trans (cong (map (renamedInputLetter (tapeNameBijection tapeMap))) (commonAlphabetRightProjection ne ke protocol left
    (reverseOrchestrationInputs inputs) rosterL (reverseEpisodeInputs inputs cap) redL group))
  (trans (pairedReducedClassProjection ne ke protocol left right inputs (retainedBirthChronologies (orchestrationSlots rosterR))
    cap redL redR tapeMap group)
  (sym (commonAlphabetRightProjection ne ke protocol right inputs rosterR cap redR (renamedInputClass (tapeNameBijection tapeMap) group))))

public export
record LogicalSlotPeer {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (chi : NameBijection name)
  (slotsL, slotsR : List (GuardSlot name key world error value))
  (i : Nat) (atL : GuardSlot name key world error value) (siteL : WordSite i slotsL atL) where
  constructor MkLogicalSlotPeer
  physicalPeer : Nat
  peerSlot : GuardSlot name key world error value
  0 peerSite : WordSite physicalPeer slotsR peerSlot
  0 peerClass : renamedInputClass chi (classifySlot atL) = classifySlot peerSlot
  0 peerLabel : renamedInputLabel chi (classifySlot atL) (slotAction atL) = slotAction peerSlot
  0 peerCopy : wordCopy (classEquality @{ne}) classifySlot (classifySlot atL) siteL =
    wordCopy (classEquality @{ne}) classifySlot (classifySlot peerSlot) peerSite

private
0 copiedSlotMap : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  {slots : List (GuardSlot name key world error value)} -> {i : Nat} -> {row : GuardSlot name key world error value} ->
  (site : WordSite i slots row) -> wordCopy (classEquality @{ne}) classifySlot (classifySlot row) site =
    wordCopy (classEquality @{ne}) fst (classifySlot row) (mapWordSite classedSlot site)
copiedSlotMap ne {row} site = logicalCopyTransport (classEquality @{ne}) (classEquality @{ne}) classifySlot fst id
  (\_, _, same => same) classedSlot (\_ => Refl) (classifySlot row) site

private
0 renamedSlotClass : {name, key, world, error : Type} -> {value : key -> Type} -> (chi : NameBijection name) ->
  (letter : (DecodeClass name, Action name key value world error)) ->
  fst (renamedInputLetter chi letter) = renamedInputClass chi (fst letter)
renamedSlotClass chi ((tag, actor), action) = Refl

||| Pair each actual letter with its native peer by its protected position
||| in the matched local class word, not by component equality or host IDs.
export
0 logicalSlotFromClassWords : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (chi : NameBijection name) ->
  (slotsL, slotsR : List (GuardSlot name key world error value)) ->
  ((group : DecodeClass name) -> map (renamedInputLetter chi)
    (classWord (classEquality @{ne}) fst group (map classedSlot slotsL)) =
    classWord (classEquality @{ne}) fst (renamedInputClass chi group) (map classedSlot slotsR)) ->
  {i : Nat} -> {row : GuardSlot name key world error value} -> (site : WordSite i slotsL row) -> LogicalSlotPeer ne chi slotsL slotsR i row site
logicalSlotFromClassWords {name} {key} {world} {error} {value} ne chi slotsL slotsR paired {i} {row} site =
  readPeer (wordCopyFromClass (classEquality @{ne}) fst (map classedSlot slotsR) (useClass targetClass targetSite))
  where
    0 code : Nat
    code = wordCopy (classEquality @{ne}) fst (classifySlot row) (mapWordSite classedSlot site)

    0 target : (DecodeClass name, Action name key value world error)
    target = renamedInputLetter chi (classedSlot row)

    0 targetClass : fst target = renamedInputClass chi (classifySlot row)
    targetClass = renamedSlotClass chi (classedSlot row)

    0 targetSite : WordSite code
      (classWord (classEquality @{ne}) fst (renamedInputClass chi (classifySlot row)) (map classedSlot slotsR)) target
    targetSite = replace {p = \letters => WordSite code letters target} (paired (classifySlot row))
      (mapWordSite (renamedInputLetter chi) (wordCopyAtClass (classEquality @{ne}) fst (mapWordSite classedSlot site)))

    0 useClass : (same : fst target = renamedInputClass chi (classifySlot row)) ->
      WordSite code (classWord (classEquality @{ne}) fst (renamedInputClass chi (classifySlot row)) (map classedSlot slotsR)) target ->
      WordSite code (classWord (classEquality @{ne}) fst (fst target) (map classedSlot slotsR)) target
    useClass same at = replace {p = \group => WordSite code (classWord (classEquality @{ne}) fst group (map classedSlot slotsR)) target} (sym same) at

    0 readPeer : (j : Nat ** (there : WordSite j (map classedSlot slotsR) target ** wordCopy (classEquality @{ne}) fst (fst target) there = code)) ->
      LogicalSlotPeer ne chi slotsL slotsR i row site
    readPeer (j ** there ** copy) = finish (unmapWordSite classedSlot slotsR there)
      where
        0 finish : (picked : GuardSlot name key world error value ** (WordSite j slotsR picked, classedSlot picked = target)) ->
          LogicalSlotPeer ne chi slotsL slotsR i row site
        finish (picked ** (pickedSite, same)) = MkLogicalSlotPeer j picked pickedSite
          (trans (sym targetClass) (sym (cong fst same))) (sym (cong snd same)) (trans (copiedSlotMap ne site)
            (trans (sym copy) (trans (unloadedCopy picked pickedSite same) (sym (copiedSlotMap ne pickedSite)))))
          where
            0 unloadedCopy : (picked : GuardSlot name key world error value) -> (pickedSite : WordSite j slotsR picked) ->
              (same : classedSlot picked = target) -> wordCopy (classEquality @{ne}) fst (fst target) there =
              wordCopy (classEquality @{ne}) fst (classifySlot picked) (mapWordSite classedSlot pickedSite)
            unloadedCopy picked pickedSite same = undoAt (classedSlot picked) (mapWordSite classedSlot pickedSite) same
              where
                0 undoAt : (letter : (DecodeClass name, Action name key value world error)) ->
                  (at : WordSite j (map classedSlot slotsR) letter) -> letter = target ->
                  wordCopy (classEquality @{ne}) fst (fst target) there = wordCopy (classEquality @{ne}) fst (fst letter) at
                undoAt _ at Refl = cong (wordCopy (classEquality @{ne}) fst (fst target)) (wordSiteUnique there at)

private
0 mappedSiteNonempty : {a, b : Type} -> (f : a -> b) -> {letters : List a} -> {letter : a} -> {i : Nat} ->
  WordSite i letters letter -> Not (map f letters = [])
mappedSiteNonempty f {letters = head :: rest} _ exact = reject (f head) (map f rest) exact
  where
    0 reject : (head : b) -> (tail : List b) -> Not (head :: tail = [])
    reject _ _ Refl impossible

private
0 classEta : {name : Type} -> (chi : NameBijection name) -> (group : DecodeClass name) ->
  (fst group, map (renameForward chi) (snd group)) = renamedInputClass chi group
classEta chi (tag, actor) = Refl

||| Pair the concrete readbacks by their *actual* priority codes. Although
||| both rosters compute those codes with separate physical indices, the
||| rank/key ordinal of each corresponding (class, copy) is identical.
export
0 independentRosterLogicalPeer : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (rosterL : CommonGuardRoster (reverseOrchestrationInputs inputs)) -> (rosterR : CommonGuardRoster inputs) ->
  (redL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (redR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (tapeMap : StableTapeRenaming inputs (retainedBirthChronologies (orchestrationSlots rosterR))) ->
  {i : Nat} -> {row : GuardSlot name key world error value} -> (site : WordSite i (commonGuardSlots ne rosterL) row) ->
  (peer : LogicalSlotPeer ne (tapeNameBijection tapeMap) (commonGuardSlots ne rosterL) (commonGuardSlots ne rosterR) i row site **
    stableSlotPriority (commonInputStableKeys ne protocol rosterL (commonGuardSlots ne rosterL)) i =
    stableSlotPriority (commonInputStableKeys ne protocol rosterR (commonGuardSlots ne rosterR)) (physicalPeer peer))
independentRosterLogicalPeer {name} {key} {world} {error} {value} ne ke protocol {finalL} {finalR}
    left right inputs cap rosterL rosterR redL redR tapeMap {i} {row} site =
  withPriority (logicalSlotFromClassWords ne (tapeNameBijection tapeMap) (commonGuardSlots ne rosterL) (commonGuardSlots ne rosterR)
    (independentRosterClassWords ne ke protocol left right inputs cap rosterL rosterR redL redR tapeMap) site)
  where
    0 commonBirths : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
      (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))
    commonBirths = retainedBirthChronologies (orchestrationSlots rosterR)

    0 physicalBirthsL : List (RegistrationEvent name key world error value)
    physicalBirthsL = rightChronology (retainedBirthChronologies (orchestrationSlots rosterL))

    0 sameScan : physicalBirthsL = leftChronology commonBirths
    sameScan = nativeActivationScanWordUnique (rightChronologyScan (retainedBirthChronologies (orchestrationSlots rosterL)))
      (leftChronologyScan commonBirths)

    0 prefixL, prefixR : DecodeClass name -> List Nat
    prefixL = stableClassPrefix ne protocol finalL (rootBirthAnchors 0 left) physicalBirthsL (transitionCount left)
    prefixR = stableClassPrefix ne protocol finalR (rootBirthAnchors 0 right) (rightChronology commonBirths) (transitionCount right)

    0 keysL, keysR : List (List Nat)
    keysL = commonInputStableKeys ne protocol rosterL (commonGuardSlots ne rosterL)
    keysR = commonInputStableKeys ne protocol rosterR (commonGuardSlots ne rosterR)

    0 presentAtSource : WordSite (wordCopy (classEquality @{ne}) fst (classifySlot row) (mapWordSite classedSlot site))
      (classWord (classEquality @{ne}) fst (classifySlot row) (classedNativeWord ne (reducedTrace redL))) (classedSlot row)
    presentAtSource = replace {p = \xs => WordSite (wordCopy (classEquality @{ne}) fst (classifySlot row) (mapWordSite classedSlot site)) xs (classedSlot row)}
      (commonAlphabetRightProjection ne ke protocol left (reverseOrchestrationInputs inputs) rosterL (reverseEpisodeInputs inputs cap) redL (classifySlot row))
      (wordCopyAtClass (classEquality @{ne}) fst (mapWordSite classedSlot site))

    0 prefixPaired : prefixL (classifySlot row) = prefixR (renamedInputClass (tapeNameBijection tapeMap) (classifySlot row))
    prefixPaired = trans (cong (\events => stableClassPrefix ne protocol finalL (rootBirthAnchors 0 left) events (transitionCount left) (classifySlot row)) sameScan)
      (trans (pairedInhabitedNativePrefix ne ke protocol left right inputs commonBirths cap redL redR tapeMap (classifySlot row) (valid (classDecision (classifySlot row)))
        (mappedSiteNonempty snd presentAtSource)) (cong prefixR (classEta (tapeNameBijection tapeMap) (classifySlot row))))
      where
        0 valid : Dec (ValidClass (classifySlot row)) -> ValidClass (classifySlot row)
        valid (Yes authenticated) = authenticated
        valid (No impossibleClass) = void (mappedSiteNonempty snd presentAtSource
          (cong (map snd) (dropInvalidNativeClass ne (reducedTrace redL) (classifySlot row) impossibleClass)))

    0 keyAtL : priorityKeyAt keysL i = Just (prefixL (classifySlot row) ++
      [wordCopy (classEquality @{ne}) classifySlot (classifySlot row) site])
    keyAtL = trans (siteStableKey ne classifySlot prefixL [] site)
      (cong (\n => Just (prefixL (classifySlot row) ++ [n])) (plusZeroRightNeutral _))

    0 withPriority : (peer : LogicalSlotPeer ne (tapeNameBijection tapeMap) (commonGuardSlots ne rosterL) (commonGuardSlots ne rosterR) i row site) ->
      (matched : LogicalSlotPeer ne (tapeNameBijection tapeMap) (commonGuardSlots ne rosterL) (commonGuardSlots ne rosterR) i row site **
        stableSlotPriority keysL i = stableSlotPriority keysR (physicalPeer matched))
    withPriority peer = (peer ** trans (cong (maybe 0 (stableKeyOrdinal keysL)) keyAtL)
      (trans (stableKeyOrdinalIgnoresPresentation _ (independentRosterKeyInventory ne ke protocol left right inputs cap rosterL rosterR))
        (cong (maybe 0 (stableKeyOrdinal keysR)) (sym (trans keyAtR (sym pairKey))))))
      where
        0 keyAtR : priorityKeyAt keysR (physicalPeer peer) = Just (prefixR (classifySlot (peerSlot peer)) ++
          [wordCopy (classEquality @{ne}) classifySlot (classifySlot (peerSlot peer)) (peerSite peer)])
        keyAtR = trans (siteStableKey ne classifySlot prefixR [] (peerSite peer))
          (cong (\n => Just (prefixR (classifySlot (peerSlot peer)) ++ [n])) (plusZeroRightNeutral _))

        0 pairKey : Just (prefixL (classifySlot row) ++ [wordCopy (classEquality @{ne}) classifySlot (classifySlot row) site]) =
          Just (prefixR (classifySlot (peerSlot peer)) ++ [wordCopy (classEquality @{ne}) classifySlot (classifySlot (peerSlot peer)) (peerSite peer)])
        pairKey = cong Just (cong2 (++) (trans prefixPaired (cong prefixR (peerClass peer))) (cong (\n => [n]) (peerCopy peer)))
