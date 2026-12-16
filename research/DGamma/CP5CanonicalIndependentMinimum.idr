module DGamma.CP5CanonicalIndependentMinimum

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalBilateralApproval
import DGamma.CP5CanonicalBilateralCatalogue
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardNormalForm
import DGamma.CP5CanonicalIndependentCatalogue
import DGamma.CP5CanonicalIndependentCells
import DGamma.CP5CanonicalIndependentEdges
import DGamma.CP5CanonicalIndependentInventory
import DGamma.CP5CanonicalLogicalSites
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalProjectedDeterminism
import DGamma.CP5CanonicalRenamedVerifier
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalReverseInputs
import DGamma.CP5CanonicalStableChoice
import DGamma.CP5CanonicalStableKeyOrder
import DGamma.CP5CanonicalStableRenaming
import DGamma.CP5CanonicalStableSlots
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5NativeChosenRoster
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
0 tableCellPack : {name, key, world, error : Type} -> {value : key -> Type} -> {protocol : RegistrationProtocol key value world error} ->
  {a, b : Action name key value world error} -> (same : a = b) -> (entries : ActionCatalogEntries protocol a) ->
  the (PackedCatalogueCell name protocol) (a ** entries) = (b ** replace {p = ActionCatalogEntries protocol} same entries)
tableCellPack Refl entries = Refl

private
0 tableCellAtSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (slots : List (GuardSlot name key world error value)) ->
  (table : WordCatalogEntries protocol (map slotAction slots)) -> {i : Nat} -> {row : GuardSlot name key world error value} ->
  (site : WordSite i slots row) -> guardRosterTableCell protocol slots table i =
    Just (slotAction row ** catalogueAtMember {protocol} slots table (siteInWord site))
tableCellAtSite protocol (first :: rest) table {i} {row} site = cong Just
  (trans (tableCellPack (slotLabelPresent first rest i row (siteSlotLookup site)) (catalogueAtID protocol first rest table i))
    (cong (\c => (slotAction row ** c)) (indexedCatalogueAtSite protocol first rest table site)))

private
0 memberOfMappedNat : (f : Nat -> Nat) -> (xs : List Nat) -> {y : Nat} -> Elem y (map f xs) ->
  (x : Nat ** (Elem x xs, f x = y))
memberOfMappedNat f [] at = void (uninhabited at)
memberOfMappedNat f (head :: _) Here = (head ** (Here, Refl))
memberOfMappedNat f (_ :: rest) (There later) = case memberOfMappedNat f rest later of
  (from ** (there, exact)) => (from ** (There there, exact))

private
0 stableDecodeInRange : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial : SystemState name key value world error} -> {slots : List (GuardSlot name key world error value)} -> {keys : List (List Nat)} ->
  (plan : StableNativeCommonCandidate ne ke protocol initial slots keys) -> (i : Nat) -> Elem i (projectedStableDomain plan) ->
  Elem (decodeStableSlotID keys i) (numberSlots 0 (length slots))
stableDecodeInRange {slots} {keys} plan i inRange = case memberOfMappedNat (stableSlotPriority keys) (numberSlots 0 (length slots)) inRange of
  (site ** (inside, matched)) => replace {p = \n => Elem n (numberSlots 0 (length slots))}
    (sym (trans (cong (decodeStableSlotID keys) (sym matched)) (decodesID (stableIDWitness plan) site inside))) inside

private
record StableReferenceSlots {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (chi : NameBijection name) (slotsL, slotsR : List (GuardSlot name key world error value)) (i, j : Nat) where
  constructor MkStableReferenceSlots
  leftRow : GuardSlot name key world error value
  0 leftSite : WordSite i slotsL leftRow
  0 logicalPeer : LogicalSlotPeer ne chi slotsL slotsR i leftRow leftSite
  0 peerDecodedIndex : physicalPeer logicalPeer = j


private
0 stableEncodeReadback : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial : SystemState name key value world error} -> {slots : List (GuardSlot name key world error value)} -> {keys : List (List Nat)} ->
  (plan : StableNativeCommonCandidate ne ke protocol initial slots keys) -> (i : Nat) -> Elem i (projectedStableDomain plan) ->
  stableSlotPriority keys (decodeStableSlotID keys i) = i
stableEncodeReadback {slots} {keys} plan i inRange = case memberOfMappedNat (stableSlotPriority keys) (numberSlots 0 (length slots)) inRange of
  (site ** (inside, matched)) => trans (cong (stableSlotPriority keys) (trans (cong (decodeStableSlotID keys) (sym matched))
    (decodesID (stableIDWitness plan) site inside))) matched

public export
0 nativeRosterMinimum : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> (right : Transitions initial finalR) -> (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (cap : NativeEpisodeInputs protocol inputs) -> (roster : CommonGuardRoster inputs) ->
  StableNativeCommonCandidate ne ke protocol initial (commonGuardSlots ne roster)
    (commonInputStableKeys ne protocol roster (commonGuardSlots ne roster))
nativeRosterMinimum ne ke protocol initial right inputs cap roster = normalizeStableReferenceReduction ne ke protocol initial right inputs roster cap
  (deleteAllClosingEpisodesSpike ne ke protocol right (MkCanonicalizationPremises (nativeRightReplay cap)))

||| Independently reconstructed rosters in the two original namespaces
||| run their own native verifier and exhaustive least-word search. The
||| accepted input correspondence, and no assumed equality of projections
||| or accepted words, determines both the stable word and its readback.
export
0 independentNativeRosterMinimum : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (rosterL : CommonGuardRoster (reverseOrchestrationInputs inputs)) -> (rosterR : CommonGuardRoster inputs) ->
  let planL = nativeRosterMinimum ne ke protocol initial left (reverseOrchestrationInputs inputs) (reverseEpisodeInputs inputs cap) rosterL
      planR = nativeRosterMinimum ne ke protocol initial right inputs cap rosterR
  in (tapeMap : StableTapeRenaming inputs (retainedBirthChronologies (orchestrationSlots rosterR)) **
    (selectedStableIDs planL = selectedStableIDs planR,
      map (renamedGuardAction (tapeNameBijection tapeMap)) (normalizedNativeActions (stableNativeCandidate planL)) =
        normalizedNativeActions (stableNativeCandidate planR)))
independentNativeRosterMinimum {name} {key} {world} {error} {value} ne ke protocol initial {finalL} {finalR} left right inputs cap rosterL rosterR =
  transportLeft (deleteAllClosingEpisodesSpike ne ke protocol left (MkCanonicalizationPremises (nativeRightReplay (reverseEpisodeInputs inputs cap))))
    (cong (\premises => deleteAllClosingEpisodesSpike ne ke protocol left (MkCanonicalizationPremises premises))
      (reverseEpisodeRightReplay inputs cap))
  where
    0 redL : ClosingFreeReduction name key world error value protocol ne ke left
    redL = deleteAllClosingEpisodesSpike ne ke protocol left (MkCanonicalizationPremises (nativeLeftReplay cap))

    0 redR : ClosingFreeReduction name key world error value protocol ne ke right
    redR = deleteAllClosingEpisodesSpike ne ke protocol right (MkCanonicalizationPremises (nativeRightReplay cap))

    0 slotsL, slotsR : List (GuardSlot name key world error value)
    slotsL = commonGuardSlots ne rosterL
    slotsR = commonGuardSlots ne rosterR
    0 keysL, keysR : List (List Nat)
    keysL = commonInputStableKeys ne protocol rosterL slotsL
    keysR = commonInputStableKeys ne protocol rosterR slotsR

    0 planL : StableNativeCommonCandidate ne ke protocol initial slotsL keysL
    planL = normalizeStableReferenceReduction ne ke protocol initial left (reverseOrchestrationInputs inputs) rosterL (reverseEpisodeInputs inputs cap) redL

    0 planR : StableNativeCommonCandidate ne ke protocol initial slotsR keysR
    planR = nativeRosterMinimum ne ke protocol initial right inputs cap rosterR

    0 tapeMap : StableTapeRenaming inputs (retainedBirthChronologies (orchestrationSlots rosterR))
    tapeMap = nativeStableTapeRenaming ne ke left right inputs (retainedBirthChronologies (orchestrationSlots rosterR))
      (nativeLeftUnique cap) (nativeRightUnique cap)

    0 chi : NameBijection name
    chi = tapeNameBijection tapeMap

    0 pairedAt : (logical : Nat) -> Elem logical (projectedStableDomain planL) ->
      StableReferenceSlots ne chi slotsL slotsR (decodeStableSlotID keysL logical) (decodeStableSlotID keysR logical)
    pairedAt logical bound = case readNumberedSlot slotsL (decodeStableSlotID keysL logical) (stableDecodeInRange planL logical bound) of
      (row ** (_, found)) => relate row (slotLookupSite slotsL (decodeStableSlotID keysL logical) found)
      where
        0 relate : (row : GuardSlot name key world error value) -> (site : WordSite (decodeStableSlotID keysL logical) slotsL row) ->
          StableReferenceSlots ne chi slotsL slotsR (decodeStableSlotID keysL logical) (decodeStableSlotID keysR logical)
        relate row site = case independentRosterLogicalPeer ne ke protocol left right inputs cap rosterL rosterR redL redR tapeMap site of
          (paired ** encodeSame) => MkStableReferenceSlots row site paired (trans
            (sym (decodesID (stableIDWitness planR) (physicalPeer paired) (siteInNumberedSlots (peerSite paired))))
            (cong (decodeStableSlotID keysR) (trans (sym encodeSame) (stableEncodeReadback planL logical bound))))

    0 leftTable : WordCatalogEntries protocol (map slotAction slotsL)
    leftTable = bilateralReductionCatalogue ne rosterL (reverseEpisodeInputs inputs cap) redR redL

    0 rightTable : WordCatalogEntries protocol (map slotAction slotsR)
    rightTable = bilateralReductionCatalogue ne rosterR cap redL redR

    0 leftReads : (i : Nat) -> Elem i (numberSlots 0 (length slotsL)) ->
      guardChoiceCell (checkedSelection (stableNativeCandidate planL)) i = guardRosterTableCell protocol slotsL leftTable i
    leftReads i bound = trans (normalizeStableReferenceCatalogueReadback ne ke protocol initial left (reverseOrchestrationInputs inputs)
      rosterL (reverseEpisodeInputs inputs cap) redL i bound)
      (cong (\reduced => guardRosterTableCell protocol slotsL (bilateralReductionCatalogue ne rosterL (reverseEpisodeInputs inputs cap) reduced redL) i)
        (cong (\premises => deleteAllClosingEpisodesSpike ne ke protocol right (MkCanonicalizationPremises premises)) (reverseEpisodeLeftReplay inputs cap)))

    0 rightReads : (i : Nat) -> Elem i (numberSlots 0 (length slotsR)) ->
      guardChoiceCell (checkedSelection (stableNativeCandidate planR)) i = guardRosterTableCell protocol slotsR rightTable i
    rightReads i bound = normalizeStableReferenceCatalogueReadback ne ke protocol initial right inputs rosterR cap redR i bound

    0 cells : (i : Nat) -> Elem i (projectedStableDomain planL) ->
      map (renameCatalogueCell {protocol} chi) (projectedStableSlotAt planL i) = projectedStableSlotAt planR i
    cells i bound = case pairedAt i bound of
      MkStableReferenceSlots row site peer peerID =>
        trans (cong (map (renameCatalogueCell {protocol} chi)) (trans (projectedStableSlotIsChoiceCell planL i)
          (trans (leftReads (decodeStableSlotID keysL i) (siteInNumberedSlots site)) (tableCellAtSite protocol slotsL leftTable site))))
          (trans (cong Just (independentRosterMemberCells ne ke protocol left inputs cap rosterL rosterR redL redR tapeMap peer))
            (sym (trans (projectedStableSlotIsChoiceCell planR i)
              (trans (cong (guardChoiceCell (checkedSelection (stableNativeCandidate planR))) (sym peerID))
                (trans (rightReads (physicalPeer peer) (siteInNumberedSlots (peerSite peer))) (tableCellAtSite protocol slotsR rightTable (peerSite peer)))))))

    0 edges : (i, j : Nat) -> Elem i (projectedStableDomain planL) -> Elem j (projectedStableDomain planL) ->
      projectedStableEdge planL i j = projectedStableEdge planR i j
    edges i j atI atJ = case (pairedAt i atI, pairedAt j atJ) of
      (MkStableReferenceSlots _ _ first indexI, MkStableReferenceSlots _ _ second indexJ) =>
        trans (independentRosterPrecedenceAt ne ke protocol left right inputs cap rosterL rosterR redL redR tapeMap first second)
          (cong2 (guardRosterEdge ne slotsR) indexI indexJ)

    0 transportLeft : (reduction : ClosingFreeReduction name key world error value protocol ne ke left) -> reduction = redL ->
      let plan = normalizeStableReferenceReduction ne ke protocol initial left (reverseOrchestrationInputs inputs) rosterL (reverseEpisodeInputs inputs cap) reduction
      in (tapeMap : StableTapeRenaming inputs (retainedBirthChronologies (orchestrationSlots rosterR)) **
        (selectedStableIDs plan = selectedStableIDs planR,
         map (renamedGuardAction (tapeNameBijection tapeMap)) (normalizedNativeActions (stableNativeCandidate plan)) =
           normalizedNativeActions (stableNativeCandidate planR)))
    transportLeft _ Refl = (tapeMap **
      (renamedStableIDsAgree ne ke protocol initial chi planL planR (independentRosterKeyInventory ne ke protocol left right inputs cap rosterL rosterR) cells edges,
       renamedStableWordAgree ne ke protocol initial chi planL planR (independentRosterKeyInventory ne ke protocol left right inputs cap rosterL rosterR) cells edges))

||| Native Part (1) itself has a reference-independent selected word. The
||| two calls construct their complete rosters and their own endpoint
||| observations before the comparison; neither uses the other's roster.
export
0 nativeTheorem73Part1IndependentRosters : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (tapeMap : StableTapeRenaming inputs (retainedBirthChronologies (orchestrationSlots (commonGuardRoster ne ke protocol left right inputs cap))) **
    map (renamedGuardAction (tapeNameBijection tapeMap))
      (normalizedNativeActions (fst (snd (nativeTheorem73Part1 ne ke protocol initial right left (reverseOrchestrationInputs inputs) (reverseEpisodeInputs inputs cap))))) =
    normalizedNativeActions (fst (snd (nativeTheorem73Part1 ne ke protocol initial left right inputs cap))))
nativeTheorem73Part1IndependentRosters ne ke protocol initial left right inputs cap =
  case independentNativeRosterMinimum ne ke protocol initial left right inputs cap
        (commonGuardRoster ne ke protocol right left (reverseOrchestrationInputs inputs) (reverseEpisodeInputs inputs cap))
        (commonGuardRoster ne ke protocol left right inputs cap) of
    (tapeMap ** (_, words)) => (tapeMap ** trans (cong (map (renamedGuardAction (tapeNameBijection tapeMap)))
      (nativeTheorem73Part1WordReadback ne ke protocol initial right left (reverseOrchestrationInputs inputs) (reverseEpisodeInputs inputs cap)))
      (trans words (sym (nativeTheorem73Part1WordReadback ne ke protocol initial left right inputs cap))))
