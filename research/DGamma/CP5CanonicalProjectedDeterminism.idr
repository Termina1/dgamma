module DGamma.CP5CanonicalProjectedDeterminism

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalBilateralApproval
import DGamma.CP5CanonicalCursor
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardNormalForm
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalSelectedMetadata
import DGamma.CP5CanonicalStableChoice
import DGamma.CP5CanonicalStableKeyOrder
import DGamma.CP5CanonicalStableSlots
import DGamma.CP5NativeEpisodeAlignment
import DGamma.Metatheory
import DGamma.Effects
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

private
0 memberMapped : {a, b : Type} -> (f : a -> b) -> {x : a} -> {xs : List a} -> Elem x xs -> Elem (f x) (map f xs)
memberMapped f Here = Here
memberMapped f (There later) = There (memberMapped f later)

private
0 memberPreimage : (f : Nat -> Nat) -> (xs : List Nat) -> {x : Nat} -> Elem x (map f xs) ->
  (from : Nat ** (Elem from xs, f from = x))
memberPreimage f [] none = void (uninhabited none)
memberPreimage f (head :: _) Here = (head ** (Here, Refl))
memberPreimage f (_ :: rest) (There later) = case memberPreimage f rest later of
  (from ** (inside, same)) => (from ** (There inside, same))

private
0 transportChronology : (decodeL, decodeR : Nat -> Nat) -> (edgeL, edgeR : Nat -> Nat -> Bool) -> (word : List Nat) ->
  ((a, b : Nat) -> Elem a word -> Elem b word -> edgeL (decodeL a) (decodeL b) = edgeR (decodeR a) (decodeR b)) ->
  Chronology edgeL (map decodeL word) -> Chronology edgeR (map decodeR word)
transportChronology decodeL decodeR edgeL edgeR [] same ChronologyEnd = ChronologyEnd
transportChronology decodeL decodeR edgeL edgeR (first :: rest) same (ChronologyStep ready later) =
  ChronologyStep atHead (transportChronology decodeL decodeR edgeL edgeR rest (\a, b, pa, pb => same a b (There pa) (There pb)) later)
  where
    0 atHead : ReadyIn edgeR (map decodeR (first :: rest)) (decodeR first)
    atHead target listed = case memberPreimage decodeR (first :: rest) listed of
      (from ** (at, exact)) => trans (cong (\source => edgeR source (decodeR first)) (sym exact))
        (trans (sym (same from first at Here)) (ready (decodeL from) (memberMapped decodeL at)))

private
0 chronologyCheckIf : {edge : Nat -> Nat -> Bool} -> {word : List Nat} -> Chronology edge word -> isJust (checkChronology edge word) = True
chronologyCheckIf topo = case checkChronologyAccepts topo of
  (_ ** success) => cong isJust success

export
0 projectedChronologyAgrees : (decodeL, decodeR : Nat -> Nat) -> (edgeL, edgeR : Nat -> Nat -> Bool) -> (word : List Nat) ->
  ((a, b : Nat) -> Elem a word -> Elem b word -> edgeL (decodeL a) (decodeL b) = edgeR (decodeR a) (decodeR b)) ->
  isJust (checkChronology edgeL (map decodeL word)) = isJust (checkChronology edgeR (map decodeR word))
projectedChronologyAgrees decodeL decodeR edgeL edgeR word same =
  compare (checkChronology edgeL (map decodeL word)) Refl (checkChronology edgeR (map decodeR word)) Refl
  where
    0 compare : (left : Maybe (Chronology edgeL (map decodeL word))) -> checkChronology edgeL (map decodeL word) = left ->
      (right : Maybe (Chronology edgeR (map decodeR word))) -> checkChronology edgeR (map decodeR word) = right ->
      isJust left = isJust right
    compare Nothing no Nothing rejects = Refl
    compare (Just _) yes (Just _) ok = Refl
    compare (Just left) yes Nothing no = sym (trans (sym (cong isJust no)) (chronologyCheckIf
      (transportChronology decodeL decodeR edgeL edgeR word same left)))
    compare Nothing no (Just right) yes = trans (sym (cong isJust no)) (chronologyCheckIf
      (transportChronology decodeR decodeL edgeR edgeL word (\a, b, pa, pb => sym (same a b pa pb)) right))

||| A finite interpreted slot is its literal action and its typed catalogue;
||| it has no physical ID or incidental registration ordinal.
public export
0 projectedSlot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (label : Nat -> Action name key value world error) ->
  ((i : Nat) -> ActionCatalogEntries protocol (label i)) -> Nat ->
  (action : Action name key value world error ** ActionCatalogEntries protocol action)
projectedSlot protocol label permits i = (label i ** permits i)

private
0 addProjectedSlot : {name, key, world, error : Type} -> {value : key -> Type} -> {protocol : RegistrationProtocol key value world error} ->
  (action : Action name key value world error ** ActionCatalogEntries protocol action) ->
  (actions : List (Action name key value world error) ** WordCatalogEntries protocol actions) ->
  (actions : List (Action name key value world error) ** WordCatalogEntries protocol actions)
addProjectedSlot (action ** permit) (rest ** permits) = (action :: rest ** (permit, permits))

private
0 projectedReadCatalogue : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (decodeL, decodeR : Nat -> Nat) ->
  (labelL, labelR : Nat -> Action name key value world error) ->
  (permitsL : (i : Nat) -> ActionCatalogEntries protocol (labelL i)) ->
  (permitsR : (i : Nat) -> ActionCatalogEntries protocol (labelR i)) ->
  (word : List Nat) -> ((i : Nat) -> Elem i word ->
    projectedSlot protocol labelL permitsL (decodeL i) = projectedSlot protocol labelR permitsR (decodeR i)) ->
  the (actions : List (Action name key value world error) ** WordCatalogEntries protocol actions)
    (map labelL (map decodeL word) ** readWordCatalog {protocol} labelL permitsL (map decodeL word)) =
  (map labelR (map decodeR word) ** readWordCatalog {protocol} labelR permitsR (map decodeR word))
projectedReadCatalogue protocol decodeL decodeR labelL labelR permitsL permitsR [] same = Refl
projectedReadCatalogue protocol decodeL decodeR labelL labelR permitsL permitsR (head :: rest) same =
  cong2 (addProjectedSlot {protocol}) (same head Here)
    (projectedReadCatalogue protocol decodeL decodeR labelL labelR permitsL permitsR rest (\i, at => same i (There at)))

private
0 sameEqualityProof : {a : Type} -> {x, y : a} -> (0 first, second : x = y) -> first = second
sameEqualityProof Refl Refl = Refl

||| Once the stable input slots and their precedence tests are fixed,
||| changing the physical interpretation does not change *any* candidate's
||| checked admissibility, including cursor and catalogue rejections.
export
0 projectedLicensedChecksAgree : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> (0 emptyL, emptyR : bindings (registry initial) = []) ->
  (decodeL, decodeR : Nat -> Nat) -> (edgeL, edgeR : Nat -> Nat -> Bool) ->
  (labelL, labelR : Nat -> Action name key value world error) ->
  (permitsL : (i : Nat) -> ActionCatalogEntries protocol (labelL i)) -> (permitsR : (i : Nat) -> ActionCatalogEntries protocol (labelR i)) ->
  (word : List Nat) -> ((i : Nat) -> Elem i word ->
    projectedSlot protocol labelL permitsL (decodeL i) = projectedSlot protocol labelR permitsR (decodeR i)) ->
  ((a, b : Nat) -> Elem a word -> Elem b word -> edgeL (decodeL a) (decodeL b) = edgeR (decodeR a) (decodeR b)) ->
  isJust (checkLicensedGuardCandidate ne ke protocol initial emptyL edgeL labelL permitsL (map decodeL word)) =
  isJust (checkLicensedGuardCandidate ne ke protocol initial emptyR edgeR labelR permitsR (map decodeR word))
projectedLicensedChecksAgree ne ke protocol initial emptyL emptyR decodeL decodeR edgeL edgeR labelL labelR permitsL permitsR word owns precedes =
  trans (licensedCheckProjects ne ke protocol initial emptyL edgeL labelL permitsL (map decodeL word))
    (trans (cong2 (&&) (projectedChronologyAgrees decodeL decodeR edgeL edgeR word precedes)
      (cong (\(actions ** permits) => projectedNativeCheck ne ke protocol initial emptyL actions permits)
        (projectedReadCatalogue protocol decodeL decodeR labelL labelR permitsL permitsR word owns)))
      (trans (cong (\vacant => isJust (checkChronology edgeR (map decodeR word)) && projectedNativeCheck ne ke protocol initial vacant
        (map labelR (map decodeR word)) (readWordCatalog {protocol} labelR permitsR (map decodeR word))) (sameEqualityProof emptyL emptyR))
        (sym (licensedCheckProjects ne ke protocol initial emptyR edgeR labelR permitsR (map decodeR word)))))

private
0 readStableSlot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial : SystemState name key value world error} -> {slots : List (GuardSlot name key world error value)} ->
  CommonCheckedWord ne ke protocol initial slots -> Nat -> Maybe (action : Action name key value world error ** ActionCatalogEntries protocol action)
readStableSlot (CommonEmptyWord _ _) i = Nothing
readStableSlot {protocol} (CommonNonemptyWord {first} {rest} {catalogue} _) i = Just
  (projectedSlot protocol (slotLabel first rest) (catalogueAtID protocol first rest catalogue) i)

public export
0 projectedStableSlotAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial : SystemState name key value world error} -> {slots : List (GuardSlot name key world error value)} -> {keys : List (List Nat)} ->
  StableNativeCommonCandidate ne ke protocol initial slots keys -> Nat ->
  Maybe (action : Action name key value world error ** ActionCatalogEntries protocol action)
projectedStableSlotAt {keys} best i = readStableSlot (checkedSelection (stableNativeCandidate best)) (decodeStableSlotID keys i)

export
0 nonemptyStableSlotLabel : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial : SystemState name key value world error} -> {first : GuardSlot name key world error value} -> {rest : List (GuardSlot name key world error value)} ->
  (found : CommonCheckedWord ne ke protocol initial (first :: rest)) -> (i : Nat) ->
  map DPair.fst (readStableSlot found i) = Just (slotLabel first rest i)
nonemptyStableSlotLabel (CommonNonemptyWord _) i = Refl

public export
0 projectedStableEdge : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial : SystemState name key value world error} -> {slots : List (GuardSlot name key world error value)} -> {keys : List (List Nat)} ->
  StableNativeCommonCandidate ne ke protocol initial slots keys -> Nat -> Nat -> Bool
projectedStableEdge {ne} {slots} {keys} best a b = guardRosterEdge ne slots (decodeStableSlotID keys a) (decodeStableSlotID keys b)

public export
0 projectedStableDomain : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial : SystemState name key value world error} -> {slots : List (GuardSlot name key world error value)} -> {keys : List (List Nat)} ->
  StableNativeCommonCandidate ne ke protocol initial slots keys -> List Nat
projectedStableDomain {slots} {keys} _ = map (stableSlotPriority keys) (numberSlots 0 (length slots))

export
0 stableIDWitness : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial : SystemState name key value world error} -> {slots : List (GuardSlot name key world error value)} -> {keys : List (List Nat)} ->
  (plan : StableNativeCommonCandidate ne ke protocol initial slots keys) ->
  StableIDPresentation (numberSlots 0 (length slots)) (stableSlotPriority keys) (decodeStableSlotID keys)
stableIDWitness {keys} plan = replace {p = \size => StableIDPresentation (numberSlots 0 size) (stableSlotPriority keys) (decodeStableSlotID keys)}
  (semanticSlotCount plan) (priorityIDsPresentStableKeys keys (semanticSlotsDistinct plan))

export
0 priorityRebase : {valid : List Nat -> Type} -> {check : (ids : List Nat) -> Maybe (valid ids)} -> {attempts : List (List Nat)} ->
  {before, after : Nat -> Nat} -> (same : before = after) -> (word : LeastCheckedWord before valid check attempts) ->
  (rebased : LeastCheckedWord after valid check attempts ** selectedWord rebased = selectedWord word)
priorityRebase Refl word = (word ** Refl)

export
0 permLength : {a : Type} -> {xs, ys : List a} -> Permutation xs ys -> length xs = length ys
permLength PermutationDone = Refl
permLength (PermutationStep turn later) = trans (swapLength turn) (permLength later)
  where
    0 swapLength : {l, r : List a} -> AdjacentSwap l r -> length l = length r
    swapLength SwapHere = Refl
    swapLength (SwapThere move) = cong S (swapLength move)

||| The two independently numbered, already inhabited searches have one
||| logical ID word when their fixed projections agree in a common accepted
||| namespace. These conditions compare only the alphabet, interpreted
||| input slots and guard precedences, not selections or successful words.
||| Thus the theorem applies to genuinely different physical presentations.
export
0 nativeStableNormalFormFromSameProjections : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) ->
  {slotsL, slotsR : List (GuardSlot name key world error value)} -> {keysL, keysR : List (List Nat)} ->
  (left : StableNativeCommonCandidate ne ke protocol initial slotsL keysL) ->
  (right : StableNativeCommonCandidate ne ke protocol initial slotsR keysR) ->
  Permutation keysL keysR ->
  ((i : Nat) -> Elem i (projectedStableDomain left) -> projectedStableSlotAt left i = projectedStableSlotAt right i) ->
  ((i, j : Nat) -> Elem i (projectedStableDomain left) -> Elem j (projectedStableDomain left) ->
    projectedStableEdge left i j = projectedStableEdge right i j) -> selectedStableIDs left = selectedStableIDs right
nativeStableNormalFormFromSameProjections ne ke protocol initial {slotsL = []} {slotsR = []} {keysL} {keysR} left right keys slots edges =
  trans (cong (map (stableSlotPriority keysL)) (emptyIDs (checkedSelection (stableNativeCandidate left))))
    (sym (cong (map (stableSlotPriority keysR)) (emptyIDs (checkedSelection (stableNativeCandidate right)))))
  where
    0 emptyIDs : (word : CommonCheckedWord ne ke protocol initial []) -> checkedSelectionIDs word = []
    emptyIDs (CommonEmptyWord _ _) = Refl
nativeStableNormalFormFromSameProjections ne ke protocol initial {slotsL = []} {slotsR = first :: later} left right keys slots edges =
  void (uninhabited {t = Z = S (length later)} (trans (sym (semanticSlotCount left)) (trans (permLength keys) (semanticSlotCount right))))
nativeStableNormalFormFromSameProjections ne ke protocol initial {slotsL = first :: later} {slotsR = []} left right keys slots edges =
  void (uninhabited {t = Z = S (length later)} (trans (sym (semanticSlotCount right)) (trans (sym (permLength keys)) (semanticSlotCount left))))
nativeStableNormalFormFromSameProjections {name} {key} {world} {error} {value} ne ke protocol initial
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
              (\ids, fitsLeft, fitsRight => projectedLicensedChecksAgree ne ke protocol initial emptyL emptyR (decodeStableSlotID keysL) (decodeStableSlotID keysR)
                (guardRosterEdge ne (firstL :: restL)) (guardRosterEdge ne (firstR :: restR))
                (slotLabel firstL restL) (slotLabel firstR restR) (catalogueAtID protocol firstL restL catalogL) (catalogueAtID protocol firstR restR catalogR) ids
                (\i, at => justInjective (trans (sym (cong (\c => readStableSlot c (decodeStableSlotID keysL i)) exactL))
                  (trans (slots i (snd (reordersSameVertices fitsLeft i) at)) (cong (\c => readStableSlot c (decodeStableSlotID keysR i)) exactR))))
                (\i, j, pi, pj => edges i j (snd (reordersSameVertices fitsLeft i) pi) (snd (reordersSameVertices fitsLeft j) pj))) stableL stableR)
              (cong (map (stableSlotPriority keysR)) atR))

export
0 selectedInStableDomain : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial : SystemState name key value world error} -> {slots : List (GuardSlot name key world error value)} -> {keys : List (List Nat)} ->
  (plan : StableNativeCommonCandidate ne ke protocol initial slots keys) -> (id : Nat) -> Elem id (selectedStableIDs plan) ->
  Elem id (projectedStableDomain plan)
selectedInStableDomain {name} {key} {world} {error} {value} {keys} {ne} {ke} {protocol} {initial} plan id seen =
  fromSelection (checkedSelection (stableNativeCandidate plan)) seen
  where
    0 fromSelection : {slots : List (GuardSlot name key world error value)} -> (found : CommonCheckedWord ne ke protocol initial slots) ->
      Elem id (map (stableSlotPriority keys) (checkedSelectionIDs found)) -> Elem id (map (stableSlotPriority keys) (numberSlots 0 (length slots)))
    fromSelection (CommonEmptyWord _ _) none = void (uninhabited none)
    fromSelection (CommonNonemptyWord {first} {rest} chosen) seen = case memberPreimage (stableSlotPriority keys) (selectedWord (selectedFromSlots chosen)) seen of
      (physical ** (inWord, mapped)) => replace {p = \n => Elem n (map (stableSlotPriority keys) (numberSlots 0 (length (first :: rest))))} mapped
        (memberMapped (stableSlotPriority keys)
          (snd (reordersSameVertices (occurrenceEnumerationSound (numberSlots 0 (length (first :: rest))) (enumerated (selectedFromSlots chosen))) physical) inWord))

||| Stable IDs really decode the labels of the produced native tape, rather
||| than comparing abstract lists that might have lost a real occurrence.
export
0 selectedStableIDsReadback : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial : SystemState name key value world error} -> {slots : List (GuardSlot name key world error value)} -> {keys : List (List Nat)} ->
  (plan : StableNativeCommonCandidate ne ke protocol initial slots keys) ->
  map (map DPair.fst . projectedStableSlotAt plan) (selectedStableIDs plan) =
    map Just (allNativeActions (certifiedTrace (checkedCommonExecution (checkedSelection (stableNativeCandidate plan)))))
selectedStableIDsReadback {name} {key} {world} {error} {value} {slots} {keys} {ne} {ke} {protocol} {initial} plan =
  read (checkedSelection (stableNativeCandidate plan)) (stableIDWitness plan)
  where
    0 read : {rows : List (GuardSlot name key world error value)} -> (found : CommonCheckedWord ne ke protocol initial rows) ->
      StableIDPresentation (numberSlots 0 (length rows)) (stableSlotPriority keys) (decodeStableSlotID keys) ->
      map (\id => map DPair.fst (readStableSlot found (decodeStableSlotID keys id))) (map (stableSlotPriority keys) (checkedSelectionIDs found)) =
        map Just (allNativeActions (certifiedTrace (checkedCommonExecution found)))
    read (CommonEmptyWord _ _) coding = Refl
    read (CommonNonemptyWord {first} {rest} {catalogue} chosen) coding = trans
      (walk (selectedWord (selectedFromSlots chosen)) (\id => snd (reordersSameVertices
        (occurrenceEnumerationSound (numberSlots 0 (length (first :: rest))) (enumerated (selectedFromSlots chosen))) id)))
      (cong (map Just) (sym (canonicalActionsMatch (wordEvidence (checkedWordRun (nativeGuardWord (selectedWitness (selectedFromSlots chosen))))))))
      where
        0 walk : (word : List Nat) -> ((id : Nat) -> Elem id word -> Elem id (numberSlots 0 (length (first :: rest)))) ->
          map (\id => Just (slotLabel first rest (decodeStableSlotID keys id))) (map (stableSlotPriority keys) word) =
            map Just (map (slotLabel first rest) word)
        walk [] inside = Refl
        walk (head :: suffix) inside = cong2 (::)
          (cong (Just . slotLabel first rest) (decodesID coding head (inside head Here)))
          (walk suffix (\id, at => inside id (There at)))

export
0 justWordInjective : {a : Type} -> (left, right : List a) -> map Just left = map Just right -> left = right
justWordInjective [] [] _ = Refl
justWordInjective [] (_ :: _) Refl impossible
justWordInjective (_ :: _) [] Refl impossible
justWordInjective {a = aContext} (x :: left) (y :: right) same = cong2 (::) (justInjective (headSame same))
  (justWordInjective left right (tailSame same))
  where
    0 headSame : {a, b : Maybe aContext} -> {xs, ys : List (Maybe aContext)} -> a :: xs = b :: ys -> a = b
    headSame Refl = Refl

    0 tailSame : {a, b : Maybe aContext} -> {xs, ys : List (Maybe aContext)} -> a :: xs = b :: ys -> xs = ys
    tailSame Refl = Refl

||| Equality of stable normal forms also gives the exact checked action word
||| in the common namespace. A physical presentation cannot discard a slot,
||| even when two of its native action labels happen to be identical.
export
0 nativeStableNormalWordFromSameProjections : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) ->
  {slotsL, slotsR : List (GuardSlot name key world error value)} -> {keysL, keysR : List (List Nat)} ->
  (left : StableNativeCommonCandidate ne ke protocol initial slotsL keysL) ->
  (right : StableNativeCommonCandidate ne ke protocol initial slotsR keysR) ->
  Permutation keysL keysR ->
  ((i : Nat) -> Elem i (projectedStableDomain left) -> projectedStableSlotAt left i = projectedStableSlotAt right i) ->
  ((i, j : Nat) -> Elem i (projectedStableDomain left) -> Elem j (projectedStableDomain left) ->
    projectedStableEdge left i j = projectedStableEdge right i j) ->
  allNativeActions (certifiedTrace (checkedCommonExecution (checkedSelection (stableNativeCandidate left)))) =
  allNativeActions (certifiedTrace (checkedCommonExecution (checkedSelection (stableNativeCandidate right))))
nativeStableNormalWordFromSameProjections ne ke protocol initial left right perm slots edges =
  justWordInjective _ _ (trans (sym (selectedStableIDsReadback left))
    (trans (read (selectedStableIDs left) (selectedInStableDomain left))
      (trans (cong (map (map DPair.fst . projectedStableSlotAt right))
        (nativeStableNormalFormFromSameProjections ne ke protocol initial left right perm slots edges))
        (selectedStableIDsReadback right))))
  where
    0 read : (word : List Nat) -> ((i : Nat) -> Elem i word -> Elem i (projectedStableDomain left)) ->
      map (map DPair.fst . projectedStableSlotAt left) word = map (map DPair.fst . projectedStableSlotAt right) word
    read [] contains = Refl
    read (head :: rest) contains = cong2 (::) (cong (map DPair.fst) (slots head (contains head Here)))
      (read rest (\id, at => contains id (There at)))

||| Equality of the finite input projection before any selected-word
||| comparison. Labels/catalogues are compared in their accepted namespace;
||| classes and birth paths, not the physical slot ordinals, determine IDs.
public export
record SameStableGuardInputs {name, key, world, error : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key} {protocol : RegistrationProtocol key value world error}
  {initial : SystemState name key value world error}
  {slotsL, slotsR : List (GuardSlot name key world error value)} {keysL, keysR : List (List Nat)}
  (left : StableNativeCommonCandidate ne ke protocol initial slotsL keysL)
  (right : StableNativeCommonCandidate ne ke protocol initial slotsR keysR) where
  constructor MkSameStableGuardInputs
  0 sameSemanticKeyInventory : Permutation keysL keysR
  0 sameInterpretedInputs : (i : Nat) -> Elem i (projectedStableDomain left) ->
    projectedStableSlotAt left i = projectedStableSlotAt right i
  0 sameSemanticPrecedences : (i, j : Nat) -> Elem i (projectedStableDomain left) -> Elem j (projectedStableDomain left) ->
    projectedStableEdge left i j = projectedStableEdge right i j

public export
record DeterministicNativeNormalForm {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key) (protocol : RegistrationProtocol key value world error)
  (initial : SystemState name key value world error) (slots : List (GuardSlot name key world error value)) (keys : List (List Nat)) where
  constructor MkDeterministicNativeNormalForm
  0 normalForm : StableNativeCommonCandidate ne ke protocol initial slots keys
  0 determinedByInputProjections : {otherSlots : List (GuardSlot name key world error value)} -> {otherKeys : List (List Nat)} ->
    (other : StableNativeCommonCandidate ne ke protocol initial otherSlots otherKeys) ->
    SameStableGuardInputs normalForm other ->
    (selectedStableIDs normalForm = selectedStableIDs other,
     allNativeActions (certifiedTrace (checkedCommonExecution (checkedSelection (stableNativeCandidate normalForm)))) =
     allNativeActions (certifiedTrace (checkedCommonExecution (checkedSelection (stableNativeCandidate other)))))

public export
0 certifyProjectedNormalForm : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {slots : List (GuardSlot name key world error value)} -> {keys : List (List Nat)} ->
  StableNativeCommonCandidate ne ke protocol initial slots keys -> DeterministicNativeNormalForm ne ke protocol initial slots keys
certifyProjectedNormalForm ne ke protocol initial computed = MkDeterministicNativeNormalForm computed (\other, fixed =>
  (nativeStableNormalFormFromSameProjections ne ke protocol initial computed other (sameSemanticKeyInventory fixed)
    (sameInterpretedInputs fixed) (sameSemanticPrecedences fixed),
   nativeStableNormalWordFromSameProjections ne ke protocol initial computed other (sameSemanticKeyInventory fixed)
    (sameInterpretedInputs fixed) (sameSemanticPrecedences fixed)))

||| Repaired Part (1) with determinism at its semantic input projection.
||| It constructs the actual checked, independent closing-free tape and
||| carries the universal comparison against every other presentation of
||| the same interpreted projection. No alternate presentation, order,
||| endpoint bridge, or search certificate is needed to invoke it.
export
0 nativeTheorem73Part1Projected : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  NativeEpisodeInputs protocol inputs ->
  (roster : CommonGuardRoster inputs ** DeterministicNativeNormalForm ne ke protocol initial (commonGuardSlots ne roster)
    (commonInputStableKeys ne protocol roster (commonGuardSlots ne roster)))
nativeTheorem73Part1Projected ne ke protocol initial left right inputs premises =
  case normalizeNativeStableCandidate ne ke protocol initial left right inputs premises of
    (roster ** computed) => (roster ** certifyProjectedNormalForm ne ke protocol initial computed)

export
0 projectedStableSlotIsChoiceCell : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial : SystemState name key value world error} -> {slots : List (GuardSlot name key world error value)} -> {keys : List (List Nat)} ->
  (plan : StableNativeCommonCandidate ne ke protocol initial slots keys) -> (i : Nat) ->
  projectedStableSlotAt plan i = guardChoiceCell (checkedSelection (stableNativeCandidate plan)) (decodeStableSlotID keys i)
projectedStableSlotIsChoiceCell {keys} plan i = read (checkedSelection (stableNativeCandidate plan))
  where
    0 read : {rows : List (GuardSlot name key world error value)} -> (pick : CommonCheckedWord ne ke protocol initial rows) -> readStableSlot pick (decodeStableSlotID keys i) = guardChoiceCell pick (decodeStableSlotID keys i)
    read (CommonEmptyWord _ _) = Refl
    read (CommonNonemptyWord _) = Refl
