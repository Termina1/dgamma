module DGamma.CP5CanonicalRenamedVerifier

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalBilateralApproval
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardNormalForm
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalStableSlots
import DGamma.CP5CanonicalStableChoice
import DGamma.CP5CanonicalStableKeyOrder
import DGamma.CP4SupportQuiescence
import DGamma.Metatheory
import DGamma.Effects
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalIndependentCatalogue
import DGamma.CP5CanonicalProjectedDeterminism
import DGamma.CP5CanonicalProjectedEquivariance
import DGamma.CP5CanonicalStableRenaming
import DGamma.CP5CanonicalWordTransport
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

private
0 packCons : {name, key, world, error : Type} -> {value : key -> Type} -> {protocol : RegistrationProtocol key value world error} ->
  PackedCatalogueCell name protocol -> (actions : List (Action name key value world error) ** WordCatalogEntries protocol actions) ->
  (actions : List (Action name key value world error) ** WordCatalogEntries protocol actions)
packCons (action ** permits) (rest ** tail) = (action :: rest ** (permits, tail))

private
0 readRenamedWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (chi : NameBijection name) ->
  (decodeL, decodeR : Nat -> Nat) -> (labelL, labelR : Nat -> Action name key value world error) ->
  (permitsL : (i : Nat) -> ActionCatalogEntries protocol (labelL i)) -> (permitsR : (i : Nat) -> ActionCatalogEntries protocol (labelR i)) ->
  (ids : List Nat) -> ((i : Nat) -> Elem i ids ->
    renameCatalogueCell {protocol} chi (labelL (decodeL i) ** permitsL (decodeL i)) = (labelR (decodeR i) ** permitsR (decodeR i))) ->
  the (actions : List (Action name key value world error) ** WordCatalogEntries protocol actions)
    (map (renamedGuardAction chi) (map labelL (map decodeL ids)) **
      renamedWordCatalogue {protocol} chi (map labelL (map decodeL ids)) (readWordCatalog {protocol} labelL permitsL (map decodeL ids))) =
  (map labelR (map decodeR ids) ** readWordCatalog {protocol} labelR permitsR (map decodeR ids))
readRenamedWord protocol chi decodeL decodeR labelL labelR permitsL permitsR [] owns = Refl
readRenamedWord protocol chi decodeL decodeR labelL labelR permitsL permitsR (head :: suffix) owns =
  cong2 (packCons {protocol}) (owns head Here) (readRenamedWord protocol chi decodeL decodeR labelL labelR permitsL permitsR suffix
    (\i, inTail => owns i (There inTail)))

||| Pointwise identical independent cells and guard edges determine the
||| whole licensed language in logical coordinates, including every
||| rejection, after a single name map. No search witness is shared.
export
0 licensedChecksUnderTapeMap : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) -> (chi : NameBijection name) ->
  (initial : SystemState name key value world error) -> (0 emptyL, emptyR : bindings (registry initial) = []) ->
  (decodeL, decodeR : Nat -> Nat) -> (edgeL, edgeR : Nat -> Nat -> Bool) ->
  (labelL, labelR : Nat -> Action name key value world error) ->
  (permitsL : (i : Nat) -> ActionCatalogEntries protocol (labelL i)) -> (permitsR : (i : Nat) -> ActionCatalogEntries protocol (labelR i)) ->
  (ids : List Nat) -> ((i : Nat) -> Elem i ids ->
    renameCatalogueCell {protocol} chi (labelL (decodeL i) ** permitsL (decodeL i)) = (labelR (decodeR i) ** permitsR (decodeR i))) ->
  ((a, b : Nat) -> Elem a ids -> Elem b ids -> edgeL (decodeL a) (decodeL b) = edgeR (decodeR a) (decodeR b)) ->
  isJust (checkLicensedGuardCandidate ne ke protocol initial emptyL edgeL labelL permitsL (map decodeL ids)) =
    isJust (checkLicensedGuardCandidate ne ke protocol initial emptyR edgeR labelR permitsR (map decodeR ids))
licensedChecksUnderTapeMap ne ke protocol chi initial emptyL emptyR decodeL decodeR edgeL edgeR labelL labelR permitsL permitsR ids owns edges =
  trans (licensedCheckProjects ne ke protocol initial emptyL edgeL labelL permitsL (map decodeL ids))
    (trans (cong2 (\topo, native => topo && native) (projectedChronologyAgrees decodeL decodeR edgeL edgeR ids edges)
      (trans (projectedNativeCheckEquivariantBetween ne ke protocol chi initial initial emptyL emptyR Refl
        (map labelL (map decodeL ids)) (readWordCatalog {protocol} labelL permitsL (map decodeL ids)))
        (cong (\(actions ** permits) => projectedNativeCheck ne ke protocol initial emptyR actions permits)
          (readRenamedWord protocol chi decodeL decodeR labelL labelR permitsL permitsR ids owns))))
      (sym (licensedCheckProjects ne ke protocol initial emptyR edgeR labelR permitsR (map decodeR ids))))

export
0 renamedStableIDsAgree : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> (chi : NameBijection name) ->
  {slotsL, slotsR : List (GuardSlot name key world error value)} -> {keysL, keysR : List (List Nat)} ->
  (left : StableNativeCommonCandidate ne ke protocol initial slotsL keysL) ->
  (right : StableNativeCommonCandidate ne ke protocol initial slotsR keysR) ->
  Permutation keysL keysR ->
  ((i : Nat) -> Elem i (projectedStableDomain left) -> map (renameCatalogueCell {protocol} chi) (projectedStableSlotAt left i) = projectedStableSlotAt right i) ->
  ((i, j : Nat) -> Elem i (projectedStableDomain left) -> Elem j (projectedStableDomain left) ->
    projectedStableEdge left i j = projectedStableEdge right i j) -> selectedStableIDs left = selectedStableIDs right
renamedStableIDsAgree ne ke protocol initial chi {slotsL = []} {slotsR = []} {keysL} {keysR} left right keys slots edges =
  trans (cong (map (stableSlotPriority keysL)) (emptyIDs (checkedSelection (stableNativeCandidate left))))
    (sym (cong (map (stableSlotPriority keysR)) (emptyIDs (checkedSelection (stableNativeCandidate right)))))
  where
    0 emptyIDs : (word : CommonCheckedWord ne ke protocol initial []) -> checkedSelectionIDs word = []
    emptyIDs (CommonEmptyWord _ _) = Refl
renamedStableIDsAgree ne ke protocol initial chi {slotsL = []} {slotsR = first :: later} left right keys slots edges =
  void (uninhabited {t = Z = S (length later)} (trans (sym (semanticSlotCount left)) (trans (permLength keys) (semanticSlotCount right))))
renamedStableIDsAgree ne ke protocol initial chi {slotsL = first :: later} {slotsR = []} left right keys slots edges =
  void (uninhabited {t = Z = S (length later)} (trans (sym (semanticSlotCount right)) (trans (sym (permLength keys)) (semanticSlotCount left))))
renamedStableIDsAgree {name} {key} {world} {error} {value} ne ke protocol initial chi
    {slotsL = firstL :: restL} {slotsR = firstR :: restR} {keysL} {keysR} left right keys slots edges =
  compareNative (checkedSelection (stableNativeCandidate left)) Refl (checkedSelection (stableNativeCandidate right)) Refl
  where
    0 equalDomain : SameVertices (projectedStableDomain left) (projectedStableDomain right)
    equalDomain = replace {p = \size => SameVertices (projectedStableDomain left) (map (stableSlotPriority keysR) (numberSlots 0 size))}
      (semanticSlotCount right) (replace {p = \size => SameVertices (map (stableSlotPriority keysL) (numberSlots 0 size))
        (map (stableSlotPriority keysR) (numberSlots 0 (length keysR)))}
        (semanticSlotCount left) (stableAlphabetsFromKeyPermutation keysL keysR keys))

    0 compareNative : (pickedL : CommonCheckedWord ne ke protocol initial (firstL :: restL)) -> checkedSelection (stableNativeCandidate left) = pickedL ->
      (pickedR : CommonCheckedWord ne ke protocol initial (firstR :: restR)) -> checkedSelection (stableNativeCandidate right) = pickedR ->
      map (stableSlotPriority keysL) (checkedSelectionIDs pickedL) = map (stableSlotPriority keysR) (checkedSelectionIDs pickedR)
    compareNative (CommonNonemptyWord {empty = emptyL} {catalogue = catalogL} foundL) exactL
        (CommonNonemptyWord {empty = emptyR} {catalogue = catalogR} foundR) exactR =
      case priorityRebase (trans (sym (cong checkedSelectionRanking exactL)) (selectedUsesSemanticPriority left)) (selectedFromSlots foundL) of
        (stableL ** atL) => case priorityRebase (trans (sym (cong checkedSelectionRanking exactR)) (selectedUsesSemanticPriority right)) (selectedFromSlots foundR) of
          (stableR ** atR) => trans (cong (map (stableSlotPriority keysL)) (sym atL))
            (trans (checkedChoiceUnderStableReindex (numberSlots 0 (length (firstL :: restL))) (numberSlots 0 (length (firstR :: restR)))
              (stableSlotPriority keysL) (decodeStableSlotID keysL) (stableSlotPriority keysR) (decodeStableSlotID keysR)
              (stableIDWitness left) (stableIDWitness right) (numberSlotsDistinct 0 (length (firstL :: restL)))
              (numberSlotsDistinct 0 (length (firstR :: restR))) equalDomain
              (\ids, fitsLeft, fitsRight => licensedChecksUnderTapeMap ne ke protocol chi initial emptyL emptyR (decodeStableSlotID keysL) (decodeStableSlotID keysR)
                (guardRosterEdge ne (firstL :: restL)) (guardRosterEdge ne (firstR :: restR))
                (slotLabel firstL restL) (slotLabel firstR restR) (catalogueAtID protocol firstL restL catalogL) (catalogueAtID protocol firstR restR catalogR) ids
                (\i, at => justInjective (trans (sym (cong (\c => map (renameCatalogueCell {protocol} chi) (guardChoiceCell c (decodeStableSlotID keysL i))) exactL))
                  (trans (cong (map (renameCatalogueCell {protocol} chi)) (sym (projectedStableSlotIsChoiceCell left i)))
                    (trans (slots i (snd (reordersSameVertices fitsLeft i) at)) (trans (projectedStableSlotIsChoiceCell right i)
                      (cong (\c => guardChoiceCell c (decodeStableSlotID keysR i)) exactR))))))
                (\i, j, pi, pj => edges i j (snd (reordersSameVertices fitsLeft i) pi) (snd (reordersSameVertices fitsLeft j) pj))) stableL stableR)
              (cong (map (stableSlotPriority keysR)) atR))

||| Equality includes the actual native action readbacks at every physical
||| occurrence, not merely equality of the logical scoring keys.
export
0 renamedStableWordAgree : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> (chi : NameBijection name) ->
  {slotsL, slotsR : List (GuardSlot name key world error value)} -> {keysL, keysR : List (List Nat)} ->
  (left : StableNativeCommonCandidate ne ke protocol initial slotsL keysL) ->
  (right : StableNativeCommonCandidate ne ke protocol initial slotsR keysR) ->
  Permutation keysL keysR ->
  ((i : Nat) -> Elem i (projectedStableDomain left) -> map (renameCatalogueCell {protocol} chi) (projectedStableSlotAt left i) = projectedStableSlotAt right i) ->
  ((i, j : Nat) -> Elem i (projectedStableDomain left) -> Elem j (projectedStableDomain left) ->
    projectedStableEdge left i j = projectedStableEdge right i j) ->
  map (renamedGuardAction chi) (allNativeActions (certifiedTrace (checkedCommonExecution (checkedSelection (stableNativeCandidate left))))) =
  allNativeActions (certifiedTrace (checkedCommonExecution (checkedSelection (stableNativeCandidate right))))
renamedStableWordAgree {name} {key} {world} {error} {value} ne ke protocol initial chi left right keys cells edges =
  justWordInjective _ _ (trans
    (sym (trans (cong (map (map (renamedGuardAction chi))) (selectedStableIDsReadback left)) (mapJust _)))
    (trans (readWord (selectedStableIDs left) (selectedInStableDomain left))
      (trans (cong (map (map DPair.fst . projectedStableSlotAt right)) (renamedStableIDsAgree ne ke protocol initial chi left right keys cells edges))
        (selectedStableIDsReadback right))))
  where
    0 mapJust : (actions : List (Action name key value world error)) -> map (map (renamedGuardAction chi)) (map Just actions) =
      map Just (map (renamedGuardAction chi) actions)
    mapJust [] = Refl
    mapJust (head :: rest) = cong (Just (renamedGuardAction chi head) ::) (mapJust rest)

    0 mappedReadback : (cell : Maybe (PackedCatalogueCell name protocol)) -> map (renamedGuardAction chi) (map DPair.fst cell) =
      map DPair.fst (map (renameCatalogueCell {protocol} chi) cell)
    mappedReadback Nothing = Refl
    mappedReadback (Just (_ ** _)) = Refl

    0 readWord : (ids : List Nat) -> ((i : Nat) -> Elem i ids -> Elem i (projectedStableDomain left)) ->
      map (map (renamedGuardAction chi)) (map (map DPair.fst . projectedStableSlotAt left) ids) =
      map (map DPair.fst . projectedStableSlotAt right) ids
    readWord [] _ = Refl
    readWord (i :: rest) contains = cong2 (::)
      (trans (mappedReadback (projectedStableSlotAt left i)) (cong (map DPair.fst) (cells i (contains i Here))))
      (readWord rest (\j, at => contains j (There at)))
