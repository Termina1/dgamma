module DGamma.R220IndependentRosters

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedPermits
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalEpisodeRoster
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5CanonicalSelectedMetadata
import DGamma.CP5CanonicalStableBirth
import DGamma.CP5CanonicalPhysicalClasses
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R13ControlHead
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.Metatheory
import DGamma.R220NormalFormWord
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import DGamma.CP5CanonicalReverseInputs
import DGamma.CP5CanonicalGuardNormalForm
import DGamma.CP5CanonicalStableSlots
import DGamma.CP5CanonicalStableRenaming
import DGamma.CP5CanonicalStableScope
import DGamma.CP5CanonicalIndependentInventory
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Effects
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220NormalFormAlphabet
import DGamma.R220NormalFormInputs
import DGamma.R220NormalFormPriority
import DGamma.R220NormalFormRoster
import DGamma.R220NormalFormTape
import DGamma.R220OrderFreeInputs
import DGamma.R220PairInputCorrespondence
import DGamma.Section3Example
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 pairInputsInAB : SameOrchestrationModuloGenerated pairNames pairKeys pairBA pairAB
pairInputsInAB = reverseOrchestrationInputs pairInputs

public export
0 pairCapitalInAB : NativeEpisodeInputs r174ProvisionProtocol pairInputsInAB
pairCapitalInAB = reverseEpisodeInputs pairInputs licensedPairNormalFormInputs

public export
0 pairRosterInAB : CommonGuardRoster pairInputsInAB
pairRosterInAB = commonGuardRoster pairNames pairKeys r174ProvisionProtocol pairBA pairAB pairInputsInAB pairCapitalInAB

public export
0 pairRosterInBA : CommonGuardRoster pairInputs
pairRosterInBA = commonGuardRoster pairNames pairKeys r174ProvisionProtocol pairAB pairBA pairInputs licensedPairNormalFormInputs

export
0 pairIndependentRostersSameKeyInventory :
  Permutation (commonInputStableKeys pairNames r174ProvisionProtocol pairRosterInAB (commonGuardSlots pairNames pairRosterInAB))
    (commonInputStableKeys pairNames r174ProvisionProtocol pairRosterInBA (commonGuardSlots pairNames pairRosterInBA))
pairIndependentRostersSameKeyInventory = independentRosterKeyInventory pairNames pairKeys r174ProvisionProtocol
  pairAB pairBA pairInputs licensedPairNormalFormInputs pairRosterInAB pairRosterInBA


private
0 abBirths : List PairBirth
abBirths =
  [ MkRegistrationEvent 5 4 providerComponent (MkRegistrationGeneration 5 3)
      (Just (MkRegistrationActivation (MkRegistrationGeneration 4 0) 2)) 0
  , MkRegistrationEvent 1 0 providerComponent (MkRegistrationGeneration 1 11)
      (Just (MkRegistrationActivation (MkRegistrationGeneration 0 1) 10)) 0
  ]

private
0 inputSlotsAB : GuardInputRoster pairNames pairKeys pairBA pairAB pairInputsInAB
inputSlotsAB = MkGuardInputRoster
  (o20AcceptedChronologyPairing pairNames pairBA pairAB (generatedGenerationBijection pairInputsInAB)
    (generatedRegistrationTree pairInputsInAB))
  (matchedRootProjection (sameExternalInputs pairInputsInAB)) (nativePaired pairCapitalInAB)

private
0 abBirthReadback : rightChronology (retainedBirthChronologies inputSlotsAB) = abBirths
abBirthReadback = trans (nativeActivationScanWordUnique
  (rightChronologyScan (retainedBirthChronologies inputSlotsAB))
  (leftChronologyScan (retainedBirthChronologies (orchestrationSlots pairSharedRoster)))) pairABBirthScan

private
0 supportedAB : (n : Nat) -> isSupported @{pairNames} @{pairKeys} n (r213PairCut 18) = True -> Either (n = 4) (n = 0)
supportedAB 0 _ = Right Refl
supportedAB 1 Refl impossible
supportedAB 2 Refl impossible
supportedAB 3 Refl impossible
supportedAB 4 _ = Left Refl
supportedAB (S (S (S (S (S _))))) Refl impossible

private
0 noThirdSupport : (xs : List Nat) -> ((x : Nat) -> Elem x xs -> Either (x = 4) (x = 0)) ->
  Not (Elem 4 xs) -> Not (Elem 0 xs) -> xs = []
noThirdSupport [] allowed no4 no0 = Refl
noThirdSupport (x :: xs) allowed no4 no0 = case allowed x Here of
  Left equal => void (no4 (replace {p = \n => Elem n (x :: xs)} equal Here))
  Right equal => void (no0 (replace {p = \n => Elem n (x :: xs)} equal Here))

private
0 supportTailFrom4 : (xs : List Nat) -> UniqueKeys (4 :: xs) ->
  ((x : Nat) -> Elem x xs -> Either (x = 4) (x = 0)) -> Elem 0 xs -> xs = [0]
supportTailFrom4 [] _ _ zero = void (uninhabited zero)
supportTailFrom4 (x :: xs) (UniqueCons no4 (UniqueCons noX _)) allowed zero = case allowed x Here of
  Left equal => void (no4 (replace {p = \n => Elem n (x :: xs)} equal Here))
  Right equal => cong2 (::) equal (noThirdSupport xs (\n, at => allowed n (There at)) (no4 . There)
    (\at => noX (replace {p = \n => Elem n xs} (sym equal) at)))

private
0 supportTailFrom0 : (xs : List Nat) -> UniqueKeys (0 :: xs) ->
  ((x : Nat) -> Elem x xs -> Either (x = 4) (x = 0)) -> Elem 4 xs -> xs = [4]
supportTailFrom0 [] _ _ four = void (uninhabited four)
supportTailFrom0 (x :: xs) (UniqueCons no0 (UniqueCons noX _)) allowed four = case allowed x Here of
  Left equal => cong2 (::) equal (noThirdSupport xs (\n, at => allowed n (There at))
    (\at => noX (replace {p = \n => Elem n xs} (sym equal) at)) (no0 . There))
  Right equal => void (no0 (replace {p = \n => Elem n (x :: xs)} equal Here))

private
0 supportPair : (xs : List Nat) -> UniqueKeys xs -> ((x : Nat) -> Elem x xs -> Either (x = 4) (x = 0)) ->
  Elem 4 xs -> Elem 0 xs -> Either (xs = [4,0]) (xs = [0,4])
supportPair [] _ _ four _ = void (uninhabited four)
supportPair (x :: xs) unique allowed four zero = case allowed x Here of
  Left equal => Left (cong2 (::) equal (supportTailFrom4 xs (replace {p = \n => UniqueKeys (n :: xs)} equal unique)
    (\n, at => allowed n (There at)) (skip4 (replace {p = \n => Elem (the Nat 0) (n :: xs)} equal zero))))
  Right equal => Right (cong2 (::) equal (supportTailFrom0 xs (replace {p = \n => UniqueKeys (n :: xs)} equal unique)
    (\n, at => allowed n (There at)) (skip0 (replace {p = \n => Elem (the Nat 4) (n :: xs)} equal four))))
  where
    0 skip4 : Elem (the Nat 0) (4 :: xs) -> Elem 0 xs
    skip4 (There later) = later

    0 skip0 : Elem (the Nat 4) (0 :: xs) -> Elem 4 xs
    skip0 (There later) = later

private
0 actualSupportPair : (end : PairState) -> end = r213PairCut 18 ->
  (s : SupportOrderingCapital Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys end) ->
  Either (orderedSupportNames s = [4,0]) (orderedSupportNames s = [0,4])
actualSupportPair _ Refl (MkSupportOrderingCapital xs order) = supportPair xs (orderUnique order)
  (\n, at => supportedAB n (orderSound order n at)) (orderComplete order 4 Refl) (orderComplete order 0 Refl)

private
0 readABProgram : (actor : Nat) -> Either (actor = 4) (actor = 0) ->
  (row : L3R65ActiveRow pairNames (r213PairCut 18) actor) -> activeComponent row = r174ProvisionParent
readABProgram actor (Left equal) row = case equal of
  Refl => cong fiberComponent (sym (justInjective (activeLookup row)))
readABProgram actor (Right equal) row = case equal of
  Refl => cong fiberComponent (sym (justInjective (activeLookup row)))

||| The fixture's protocol has exactly one defined tag. Any nonempty
||| permit list, whatever the actual normalizer put in it, approves zero.
private
0 zeroFromPermit : (action : PairAction) -> (entries : ActionCatalogEntries r174ProvisionProtocol action) ->
  NonemptyChildPermit r174ProvisionProtocol action entries -> ZeroTagEntry action entries
zeroFromPermit (OInsert _ (ChildOf _) _) [] present = void (present Refl)
zeroFromPermit (OInsert _ (ChildOf _) _) (MkCatalogEntry 0 exact :: _) _ = Here
zeroFromPermit (OInsert _ (ChildOf _) _) (MkCatalogEntry (S tag) exact :: _) _ = case exact of Refl impossible
zeroFromPermit (OInsert _ Root _) _ _ = ()
zeroFromPermit (ORetire _) _ _ = ()
zeroFromPermit (ORemove _) _ _ = ()
zeroFromPermit (LBegin _) _ _ = ()
zeroFromPermit (LAdvance _) _ _ = ()
zeroFromPermit (LLeave _) _ _ = ()
zeroFromPermit (LDivert _) _ _ = ()
zeroFromPermit (LUnload _) _ _ = ()

private
0 acceptAuditedPair : (0 empty : bindings (registry (r213PairCut 0)) = []) ->
  (edge : Nat -> Nat -> Bool) -> (label : Nat -> PairAction) ->
  (permits : (id : Nat) -> ActionCatalogEntries r174ProvisionProtocol (label id)) ->
  (winner : List Nat) -> (known : List Nat) ->
  isJust (checkLicensedGuardCandidate pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) empty edge label permits known) = True ->
  ((id : Nat) -> Elem id winner -> Elem id known) -> Chronology edge winner -> map label winner = pairNormalActions ->
  isJust (checkLicensedGuardCandidate pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) empty edge label permits winner) = True
acceptAuditedPair empty edge label permits winner known checked covers ordered exact =
  case certify (map label winner) (readWordCatalog {protocol = r174ProvisionProtocol} label permits winner)
      (allTags winner covers) exact of
    (word ** (safe, approved)) => licensedCandidateAccepts pairNames pairKeys r174ProvisionProtocol empty
      edge label permits winner ordered word licensedPairPlanTotal Refl Refl safe approved
  where
    0 allTags : (word : List Nat) -> ((id : Nat) -> Elem id word -> Elem id known) ->
      ZeroTagEntries (map label word) (readWordCatalog {protocol = r174ProvisionProtocol} label permits word)
    allTags [] _ = ()
    allTags (head :: tail) inside = (zeroFromPermit (label head) (permits head)
      (licensedOccurrencePermit pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) empty edge label permits known
        checked head (inside head Here)), allTags tail (\id, at => inside id (There at)))

    0 certify : (actions : List PairAction) -> (entries : WordCatalogEntries r174ProvisionProtocol actions) ->
      ZeroTagEntries actions entries -> actions = pairNormalActions ->
      (word : CanonicalWord pairNames pairKeys actions (licensedTrace licensedPairNormalPlan) **
        (cursorWordSafe word = True, WordTagsApproved r174ProvisionProtocol word entries))
    certify _ entries tags Refl = (licensedPairPlanWord ** (licensedPairPlanSafe, licensedPairPlanTags entries tags))

private
0 readAuditedPair : (first : PairSlot) -> (rest : List PairSlot) -> (keys : List (List Nat)) ->
  (winner : List Nat) -> Reorders (numberSlots 0 (length (first :: rest))) winner ->
  Chronology (guardRosterEdge pairNames (first :: rest)) winner ->
  (word : CanonicalWord pairNames pairKeys (map (slotLabel first rest) winner) (licensedTrace licensedPairNormalPlan)) ->
  prefixAudit (stableSlotPriority keys) (slotLabel first rest) (numberSlots 0 (length (first :: rest))) winner word = True ->
  (picked : CommonCheckedWord pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) (first :: rest)) ->
  checkedSelectionRanking picked = stableSlotPriority keys ->
  allNativeActions (certifiedTrace (checkedCommonExecution picked)) = pairNormalActions
readAuditedPair first rest keys winner perm ordered word audit (CommonNonemptyWord {empty} {catalogue} picked) ranking =
  trans (canonicalActionsMatch (wordEvidence (checkedWordRun (nativeGuardWord (selectedWitness (selectedFromSlots picked))))))
    (trans (cong (map (slotLabel first rest)) winnerIDs) literal)
  where
    0 literal : map (slotLabel first rest) winner = pairNormalActions
    literal = trans (sym (canonicalActionsMatch word)) (canonicalActionsMatch licensedPairPlanWord)

    0 winnerIDs : selectedWord (selectedFromSlots picked) = winner
    winnerIDs = compareBest (selectedRanking picked) (selectedFromSlots picked) ranking
      where
        0 compareBest : (rank : Nat -> Nat) ->
          (best : LeastCheckedWord rank
            (LicensedGuardWord Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol pairNames pairKeys
              (r213PairCut 0) (guardRosterEdge pairNames (first :: rest)) (slotLabel first rest))
            (checkLicensedGuardCandidate pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) empty
              (guardRosterEdge pairNames (first :: rest)) (slotLabel first rest) (catalogueAtID r174ProvisionProtocol first rest catalogue))
            (allOccurrenceOrders (numberSlots 0 (length (first :: rest))))) ->
          rank = stableSlotPriority keys -> selectedWord best = winner
        compareBest _ best Refl = againstAudit
          (leastFromAuditedWord (guardRosterEdge pairNames (first :: rest)) (stableSlotPriority keys) (slotLabel first rest)
            (r213PairCut 0) empty (catalogueAtID r174ProvisionProtocol first rest catalogue) (numberSlots 0 (length (first :: rest)))
            winner word (numberSlotsDistinct 0 (length (first :: rest))) perm audit
            (acceptAuditedPair empty (guardRosterEdge pairNames (first :: rest)) (slotLabel first rest)
              (catalogueAtID r174ProvisionProtocol first rest catalogue) winner (selectedWord best) (actuallyChecked best)
              (\id, at => fst (reordersSameVertices (occurrenceEnumerationSound (numberSlots 0 (length (first :: rest)))
                  (enumerated best)) id) (snd (reordersSameVertices perm id) at)) ordered literal))
          where
            0 againstAudit : (known : LeastCheckedWord (stableSlotPriority keys)
              (LicensedGuardWord Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol pairNames pairKeys
                (r213PairCut 0) (guardRosterEdge pairNames (first :: rest)) (slotLabel first rest))
              (checkLicensedGuardCandidate pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) empty
                (guardRosterEdge pairNames (first :: rest)) (slotLabel first rest) (catalogueAtID r174ProvisionProtocol first rest catalogue))
              (allOccurrenceOrders (numberSlots 0 (length (first :: rest)))) ** selectedWord known = winner) ->
              selectedWord best = winner
            againstAudit (known ** readback) = trans (leastCheckedIDsUnique best known) readback

||| Check a single proposed permutation by consuming IDs, not by opening
||| the exhaustive search domain.
private
0 checkAuditPermutation : (pool, word : List Nat) -> Maybe (Reorders pool word)
checkAuditPermutation [] [] = Just EmptyReorder
checkAuditPermutation [] (_ :: _) = Nothing
checkAuditPermutation (id :: pool) word = case takeID id word of
  Nothing => Nothing
  Just (suffix ** removed) => map (\tail => InsertReorder tail removed) (checkAuditPermutation pool suffix)
  where
    0 takeID : (wanted : Nat) -> (word : List Nat) -> Maybe (suffix : List Nat ** InsertOccurrence wanted suffix word)
    takeID wanted [] = Nothing
    takeID wanted (head :: tail) = case decEq @{pairNames} wanted head of
      Yes Refl => Just (tail ** OccurrenceFirst)
      No _ => case takeID wanted tail of
        Nothing => Nothing
        Just (suffix ** removed) => Just (head :: suffix ** OccurrenceLater removed)

private
supportWord : Bool -> List Nat
supportWord True = [4,0]
supportWord False = [0,4]

private
0 fixtureBirths : Bool -> List PairBirth
fixtureBirths True = abBirths
fixtureBirths False = pairRightBirths

private
fixtureControlScan : Bool -> List (Nat, Bool, RegistrationGeneration Nat)
fixtureControlScan True =
  [(4, False, MkRegistrationGeneration 5 3), (6, True, MkRegistrationGeneration 5 3),
   (12, False, MkRegistrationGeneration 1 11), (14, True, MkRegistrationGeneration 1 11)]
fixtureControlScan False =
  [(4, False, MkRegistrationGeneration 1 3), (6, True, MkRegistrationGeneration 1 3),
   (12, False, MkRegistrationGeneration 5 11), (14, True, MkRegistrationGeneration 5 11)]

private
0 fixtureActivation : Nat -> List Nat -> List PairSlot
fixtureActivation position [] = []
fixtureActivation position (actor :: tail) =
  map (MkGuardSlot (ActivationSlot position) (S position)) [LBegin actor, LAdvance actor] ++
  fixtureActivation (S position) tail

private
0 fixtureTail : Bool -> Bool -> List PairSlot
fixtureTail fromAB fourFirst = map (MkGuardSlot RootInputSlot 0) (drop 1 pairLiteralRootWord) ++
  map (controlEntry pairNames born support)
    (referenceControlRows (retainedControlWord pairNames (birthStamps born) id (fixtureControlScan fromAB))) ++
  map (birthEntry pairNames support) born ++ fixtureActivation 0 support
  where
    0 born : List PairBirth
    born = fixtureBirths fromAB

    support : List Nat
    support = supportWord fourFirst

private
0 fixtureAnchors : Bool -> List (RegistrationGeneration Nat)
fixtureAnchors _ = [MkRegistrationGeneration 4 0, MkRegistrationGeneration 0 1,
  MkRegistrationGeneration 6 7, MkRegistrationGeneration 2 15]

private
0 fixtureABAnchors : rootBirthAnchors 0 pairAB = fixtureAnchors True
fixtureABAnchors = Refl

private
0 fixtureBAAnchors : rootBirthAnchors 0 pairBA = fixtureAnchors False
fixtureBAAnchors = Refl

private
0 fixtureKeys : Bool -> Bool -> List (List Nat)
fixtureKeys fromAB fourFirst = stableSlotKeys pairNames r174ProvisionProtocol (r213PairCut 18)
  (fixtureAnchors fromAB) (fixtureBirths fromAB) 18 (pairNormalFirst :: fixtureTail fromAB fourFirst)

private
fixtureWinner : Bool -> Bool -> List Nat
fixtureWinner fromAB fourFirst = [0,1,2,3,4,5,6,7, begin4, birth5, retire5, remove5, S begin4,
  begin0, birth1, retire1, remove1, S begin0]
  where
    begin4, begin0, birth5, birth1, retire5, remove5, retire1, remove1 : Nat
    begin4 = if fourFirst then 14 else 16
    begin0 = if fourFirst then 16 else 14
    birth5 = if fromAB then 12 else 13
    birth1 = if fromAB then 13 else 12
    retire5 = if fromAB then 8 else 10
    remove5 = S retire5
    retire1 = if fromAB then 10 else 8
    remove1 = S retire1

private
0 fixtureLiteral : (fromAB, fourFirst : Bool) ->
  map (slotLabel pairNormalFirst (fixtureTail fromAB fourFirst)) (fixtureWinner fromAB fourFirst) = pairNormalActions
fixtureLiteral True True = Refl
fixtureLiteral True False = Refl
fixtureLiteral False True = Refl
fixtureLiteral False False = Refl

private
0 fixtureWord : (fromAB, fourFirst : Bool) ->
  CanonicalWord pairNames pairKeys (map (slotLabel pairNormalFirst (fixtureTail fromAB fourFirst)) (fixtureWinner fromAB fourFirst))
    (licensedTrace licensedPairNormalPlan)
fixtureWord fromAB fourFirst = replace {p = \actions => CanonicalWord pairNames pairKeys actions (licensedTrace licensedPairNormalPlan)}
  (sym (fixtureLiteral fromAB fourFirst)) licensedPairPlanWord

||| Evaluate only the known route's cuts, without normalizing any dependent
||| tape proof or calling the permutation search. The equation below ties
||| this scalar computation to the audit on the already certified word.
private
0 auditKnownRoute : (Nat -> Nat) -> (Nat -> PairAction) -> PairState -> List Nat -> List Nat -> Bool
auditKnownRoute _ _ _ _ [] = True
auditKnownRoute rank label cut pool (head :: tail) = inPool head pool && (boundAt rank label cut pool head &&
  case checkedApplyAction @{pairNames} @{pairKeys} (label head) cut of
    Nothing => False
    Just (_, next) => auditKnownRoute rank label next (stripVertex head pool) tail)

private
0 auditOnCheckedRoute : (rank : Nat -> Nat) -> (label : Nat -> PairAction) -> (pool, ids : List Nat) ->
  {0 start, end : PairState} -> {0 trace : Transitions start end} ->
  (word : CanonicalWord pairNames pairKeys (map label ids) trace) ->
  prefixAudit rank label pool ids word = auditKnownRoute rank label start pool ids
auditOnCheckedRoute rank label pool [] WordEnd = Refl
auditOnCheckedRoute rank label pool (head :: tail) (WordStep {first} _ _ checked _ later) =
  rewrite checked in cong (\ok => inPool head pool && (boundAt rank label first pool head && ok))
    (auditOnCheckedRoute rank label (stripVertex head pool) tail later)

private
fixtureKeyTable : Bool -> Bool -> List (List Nat)
fixtureKeyTable fromAB fourFirst = map (\i => [0,i]) (numberSlots 0 8) ++
  (if fromAB then controls 0 ++ controls 1 ++ [birth 0, birth 1]
     else controls 1 ++ controls 0 ++ [birth 1, birth 0]) ++
  (if fourFirst then activation 0 ++ activation 1 else activation 1 ++ activation 0)
  where
    birth : Nat -> List Nat
    birth owner = [1,3,0,owner,1,5,1,0,0,owner,0]

    controls : Nat -> List (List Nat)
    controls owner = [[1,3,0,owner,2,5,1,0,0,owner,0], [1,3,0,owner,3,5,1,0,0,owner,0]]

    activation : Nat -> List (List Nat)
    activation owner = [[1,3,0,owner,4,3,0,owner,0], [1,3,0,owner,4,3,0,owner,1]]

private
0 fixtureKeysExact : (fromAB, fourFirst : Bool) -> fixtureKeys fromAB fourFirst = fixtureKeyTable fromAB fourFirst
fixtureKeysExact True True = Refl
fixtureKeysExact True False = Refl
fixtureKeysExact False True = Refl
fixtureKeysExact False False = Refl

private
0 fixtureRoutePassesAudit : (fromAB, fourFirst : Bool) ->
  auditKnownRoute (stableSlotPriority (fixtureKeyTable fromAB fourFirst)) (slotLabel pairNormalFirst (fixtureTail fromAB fourFirst))
    (r213PairCut 0) (numberSlots 0 (length (pairNormalFirst :: fixtureTail fromAB fourFirst))) (fixtureWinner fromAB fourFirst) = True
fixtureRoutePassesAudit True True = Refl
fixtureRoutePassesAudit True False = Refl
fixtureRoutePassesAudit False True = Refl
fixtureRoutePassesAudit False False = Refl

private
0 auditPrecedence : (Nat -> Nat -> Bool) -> List Nat -> Bool
auditPrecedence edge [] = True
auditPrecedence edge (head :: tail) = allList (\from => not (edge from head)) (head :: tail) && auditPrecedence edge tail

private
0 auditedChronology : (edge : Nat -> Nat -> Bool) -> (word : List Nat) -> auditPrecedence edge word = True -> Chronology edge word
auditedChronology edge [] _ = ChronologyEnd
auditedChronology edge (head :: tail) good = ChronologyStep
  (noIncoming (head :: tail) (boolAndLeft _ _ good)) (auditedChronology edge tail (boolAndRight _ _ good))
  where
    0 noIncoming : (pool : List Nat) -> allList (\from => not (edge from head)) pool = True -> ReadyIn edge pool head
    noIncoming (first :: rest) ok _ Here = invert (edge first head) (boolAndLeft _ _ ok)
      where
        0 invert : (b : Bool) -> not b = True -> b = False
        invert False _ = Refl
        invert True Refl impossible
    noIncoming (_ :: rest) ok from (There at) = noIncoming rest (boolAndRight _ _ ok) from at

private
0 readFixtureWord : (fromAB, fourFirst : Bool) ->
  (picked : CommonCheckedWord pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) (pairNormalFirst :: fixtureTail fromAB fourFirst)) ->
  checkedSelectionRanking picked = stableSlotPriority (fixtureKeys fromAB fourFirst) ->
  allNativeActions (certifiedTrace (checkedCommonExecution picked)) = pairNormalActions
readFixtureWord fromAB fourFirst picked ranking = readAuditedPair pairNormalFirst (fixtureTail fromAB fourFirst)
  (fixtureKeys fromAB fourFirst) (fixtureWinner fromAB fourFirst) (positive test permutes)
  (auditedChronology edge (fixtureWinner fromAB fourFirst) chronological) (fixtureWord fromAB fourFirst)
  (trans (auditOnCheckedRoute (stableSlotPriority (fixtureKeys fromAB fourFirst)) (slotLabel pairNormalFirst (fixtureTail fromAB fourFirst))
    domain (fixtureWinner fromAB fourFirst) (fixtureWord fromAB fourFirst))
    (replace {p = \keys => auditKnownRoute (stableSlotPriority keys) (slotLabel pairNormalFirst (fixtureTail fromAB fourFirst))
      (r213PairCut 0) domain (fixtureWinner fromAB fourFirst) = True}
      (sym (fixtureKeysExact fromAB fourFirst)) (fixtureRoutePassesAudit fromAB fourFirst))) picked ranking
  where
    0 domain : List Nat
    domain = numberSlots 0 (length (pairNormalFirst :: fixtureTail fromAB fourFirst))

    0 edge : Nat -> Nat -> Bool
    edge = guardRosterEdge pairNames (pairNormalFirst :: fixtureTail fromAB fourFirst)

    0 test : Maybe (Reorders domain (fixtureWinner fromAB fourFirst))
    test = checkAuditPermutation domain (fixtureWinner fromAB fourFirst)

    0 positive : {a : Type} -> (seen : Maybe a) -> isJust seen = True -> a
    positive Nothing Refl impossible
    positive (Just value) _ = value

    0 checkPermutation : (ab, support : Bool) -> isJust (checkAuditPermutation
      (numberSlots 0 (length (pairNormalFirst :: fixtureTail ab support))) (fixtureWinner ab support)) = True
    checkPermutation True True = Refl
    checkPermutation True False = Refl
    checkPermutation False True = Refl
    checkPermutation False False = Refl

    0 permutes : isJust test = True
    permutes = checkPermutation fromAB fourFirst

    0 checkPrecedence : (ab, support : Bool) ->
      auditPrecedence (guardRosterEdge pairNames (pairNormalFirst :: fixtureTail ab support)) (fixtureWinner ab support) = True
    checkPrecedence True True = Refl
    checkPrecedence True False = Refl
    checkPrecedence False True = Refl
    checkPrecedence False False = Refl

    0 chronological : auditPrecedence edge (fixtureWinner fromAB fourFirst) = True
    chronological = checkPrecedence fromAB fourFirst

private
0 readFixtureActivations : {0 endL, endR : PairState} ->
  {0 left : Transitions (r213PairCut 0) endL} -> {0 right : Transitions (r213PairCut 0) endR} ->
  {inputs : SameOrchestrationModuloGenerated pairNames pairKeys left right} ->
  endL = r213PairCut 18 -> currentNameBijection (endpointRenaming inputs) = identityNameBijection ->
  (owners : List Nat) -> (physical : (actor : Nat) -> Elem actor owners -> PairedSupportedActivation inputs actor) ->
  ((actor : Nat) -> Elem actor owners -> Either (actor = 4) (actor = 0)) -> (position : Nat) ->
  collectActivations owners physical position = fixtureActivation position owners
readFixtureActivations _ _ [] _ _ _ = Refl
readFixtureActivations {inputs} endExact names (actor :: tail) physical supported position = cong2 (++)
  (cong (map (MkGuardSlot (ActivationSlot position) (S position))) (letterWord
    (currentNameBijection (endpointRenaming inputs)) (activationComponent (physical actor Here)) names componentExact))
  (readFixtureActivations endExact names tail (\other, at => physical other (There at))
    (\other, at => supported other (There at)) (S position))
  where
    0 componentExact : activationComponent (physical actor Here) = r174ProvisionParent
    componentExact = trans (sym (leftActivationComponent (physical actor Here)))
      (readRow (leftActivationRow (physical actor Here)) endExact)
      where
        0 readRow : {0 end : PairState} -> (row : L3R65ActiveRow pairNames end actor) -> end = r213PairCut 18 ->
          activeComponent row = r174ProvisionParent
        readRow row Refl = readABProgram actor (supported actor Here) row

    0 letterWord : (rho : NameBijection Nat) -> (component : Component ToyKey ToyValue ToyRuntime String) ->
      rho = identityNameBijection -> component = r174ProvisionParent ->
      activationWord (renameForward rho actor) (componentProgram component) = the (List PairAction) [LBegin actor, LAdvance actor]
    letterWord _ _ Refl Refl = Refl

private
0 readSelectionThroughLayout : (fromAB, fourFirst : Bool) -> (slots : List PairSlot) -> (keys : List (List Nat)) ->
  slots = pairNormalFirst :: fixtureTail fromAB fourFirst -> keys = fixtureKeys fromAB fourFirst ->
  (plan : StableNativeCommonCandidate pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) slots keys) ->
  allNativeActions (certifiedTrace (checkedCommonExecution (checkedSelection (stableNativeCandidate plan)))) = pairNormalActions
readSelectionThroughLayout fromAB fourFirst _ _ Refl Refl plan = readFixtureWord fromAB fourFirst
  (checkedSelection (stableNativeCandidate plan)) (selectedUsesSemanticPriority plan)

private
0 readRealRoster : {endL, endR : PairState} ->
  {0 left : Transitions (r213PairCut 0) endL} -> {0 right : Transitions (r213PairCut 0) endR} ->
  {inputs : SameOrchestrationModuloGenerated pairNames pairKeys left right} ->
  (roster : CommonGuardRoster inputs) -> (fromAB : Bool) ->
  endL = r213PairCut 18 -> endR = r213PairCut 18 ->
  currentNameBijection (endpointRenaming inputs) = identityNameBijection ->
  rootProjection pairNames right = pairLiteralRootWord ->
  rightChronology (retainedBirthChronologies (orchestrationSlots roster)) = fixtureBirths fromAB ->
  l3r13ControlRoster pairNames 0 [] right = fixtureControlScan fromAB ->
  rootBirthAnchors 0 right = fixtureAnchors fromAB -> transitionCount right = 18 ->
  (plan : StableNativeCommonCandidate pairNames pairKeys r174ProvisionProtocol (r213PairCut 0)
    (commonGuardSlots pairNames roster) (commonInputStableKeys pairNames r174ProvisionProtocol roster (commonGuardSlots pairNames roster))) ->
  allNativeActions (certifiedTrace (checkedCommonExecution (checkedSelection (stableNativeCandidate plan)))) = pairNormalActions
readRealRoster {endL} {endR} {right} {inputs} (MkCommonGuardRoster orchestration activation) fromAB
    leftEnd rightEnd names rootsExact birthsExact controlsExact anchorsExact countExact plan =
  case actualSupportPair endL leftEnd order of
    Left first4 => readWith True first4
    Right first0 => readWith False first0
  where
    0 order : SupportOrderingCapital Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys endL
    order = rosterSupportOrder activation

    0 support : List Nat
    support = orderedSupportNames order

    0 permittedOwners : (actor : Nat) -> Elem actor support -> Either (actor = 4) (actor = 0)
    permittedOwners actor at = supportedAB actor (replace {p = \state => isSupported @{pairNames} @{pairKeys} actor state = True}
      leftEnd (orderSound (orderedSupportLinearization order) actor at))

    0 mappedOwners : (rho : NameBijection Nat) -> rho = identityNameBijection -> (owners : List Nat) ->
      map (renameForward rho) owners = owners
    mappedOwners _ Refl [] = Refl
    mappedOwners _ Refl (owner :: tail) = cong (owner ::) (mappedOwners identityNameBijection Refl tail)

    0 slots : List PairSlot
    slots = commonGuardSlots pairNames (MkCommonGuardRoster orchestration activation)

    0 readWith : (fourFirst : Bool) -> support = supportWord fourFirst ->
      allNativeActions (certifiedTrace (checkedCommonExecution (checkedSelection (stableNativeCandidate plan)))) = pairNormalActions
    readWith fourFirst owners = readSelectionThroughLayout fromAB fourFirst slots
      (commonInputStableKeys pairNames r174ProvisionProtocol (MkCommonGuardRoster orchestration activation) slots)
      slotsExact (readKeys endR (rootBirthAnchors 0 right) (rightChronology (retainedBirthChronologies orchestration))
        (transitionCount right) slots rightEnd anchorsExact birthsExact countExact slotsExact) plan
      where
        0 auditedSlots : List PairSlot
        auditedSlots = pairNormalFirst :: fixtureTail fromAB fourFirst

        0 readKeys : (end : PairState) -> (anchors : List (RegistrationGeneration Nat)) -> (births : List PairBirth) ->
          (size : Nat) -> (rows : List PairSlot) -> end = r213PairCut 18 -> anchors = fixtureAnchors fromAB ->
          births = fixtureBirths fromAB -> size = 18 -> rows = auditedSlots ->
          stableSlotKeys pairNames r174ProvisionProtocol end anchors births size rows = fixtureKeys fromAB fourFirst
        readKeys _ _ _ _ _ Refl Refl Refl Refl Refl = Refl

        0 readRows : (roots : List PairAction) -> (births : List PairBirth) -> (referenceOwners : List Nat) ->
          (controls : List (Nat, Bool, RegistrationGeneration Nat)) -> (episodes : List PairSlot) ->
          roots = pairLiteralRootWord -> births = fixtureBirths fromAB -> referenceOwners = supportWord fourFirst ->
          controls = fixtureControlScan fromAB -> episodes = fixtureActivation 0 (supportWord fourFirst) ->
          map (MkGuardSlot RootInputSlot 0) roots ++
            map (controlEntry pairNames births referenceOwners) (referenceControlRows (retainedControlWord pairNames (birthStamps births) id controls)) ++
            map (birthEntry pairNames referenceOwners) births ++ episodes = auditedSlots
        readRows _ _ _ _ _ Refl Refl Refl Refl Refl = Refl

        0 slotsExact : slots = auditedSlots
        slotsExact = readRows (rootProjection pairNames right) (rightChronology (retainedBirthChronologies orchestration))
          (map (renameForward (currentNameBijection (endpointRenaming inputs))) support) (l3r13ControlRoster pairNames 0 [] right)
          (collectActivations support (rosterActivation activation) 0) rootsExact birthsExact
          (trans (mappedOwners (currentNameBijection (endpointRenaming inputs)) names support) owners) controlsExact
          (trans (readFixtureActivations leftEnd names support (rosterActivation activation) permittedOwners 0)
            (cong (fixtureActivation 0) owners))

public export
0 pairSelectedInAB : StableNativeCommonCandidate pairNames pairKeys r174ProvisionProtocol (r213PairCut 0)
  (commonGuardSlots pairNames pairRosterInAB)
  (commonInputStableKeys pairNames r174ProvisionProtocol pairRosterInAB (commonGuardSlots pairNames pairRosterInAB))
pairSelectedInAB = normalizeStableReferenceReduction pairNames pairKeys r174ProvisionProtocol (r213PairCut 0)
  pairAB pairInputsInAB pairRosterInAB pairCapitalInAB
  (deleteAllClosingEpisodesSpike pairNames pairKeys r174ProvisionProtocol pairAB
    (MkCanonicalizationPremises (nativeRightReplay pairCapitalInAB)))

public export
0 pairSelectedInBA : StableNativeCommonCandidate pairNames pairKeys r174ProvisionProtocol (r213PairCut 0)
  (commonGuardSlots pairNames pairRosterInBA)
  (commonInputStableKeys pairNames r174ProvisionProtocol pairRosterInBA (commonGuardSlots pairNames pairRosterInBA))
pairSelectedInBA = normalizeStableReferenceReduction pairNames pairKeys r174ProvisionProtocol (r213PairCut 0)
  pairBA pairInputs pairRosterInBA licensedPairNormalFormInputs
  (deleteAllClosingEpisodesSpike pairNames pairKeys r174ProvisionProtocol pairBA
    (MkCanonicalizationPremises (nativeRightReplay licensedPairNormalFormInputs)))

private
0 pairBABirths : rightChronology (retainedBirthChronologies (orchestrationSlots pairRosterInBA)) = fixtureBirths False
pairBABirths = trans (nativeActivationScanWordUnique
  (rightChronologyScan (retainedBirthChronologies (orchestrationSlots pairRosterInBA)))
  (rightChronologyScan (retainedBirthChronologies (orchestrationSlots pairSharedRoster)))) pairSharedBirths

export
0 pairSelectedNativeWordAB :
  allNativeActions (certifiedTrace (checkedCommonExecution (checkedSelection (stableNativeCandidate pairSelectedInAB)))) = pairNormalActions
pairSelectedNativeWordAB = readRealRoster pairRosterInAB True licensedPairNormalEnd Refl
  (trans (reverseOrchestrationNames pairInputs) (cong reverseNameMap pairEndpointNamesIdentity)) Refl
  (trans (nativeActivationScanWordUnique
    (rightChronologyScan (retainedBirthChronologies (orchestrationSlots pairRosterInAB)))
    (rightChronologyScan (retainedBirthChronologies inputSlotsAB))) abBirthReadback)
  Refl fixtureABAnchors Refl pairSelectedInAB

export
0 pairSelectedNativeWordBA :
  allNativeActions (certifiedTrace (checkedCommonExecution (checkedSelection (stableNativeCandidate pairSelectedInBA)))) = pairNormalActions
pairSelectedNativeWordBA = readRealRoster pairRosterInBA False Refl licensedPairNormalEnd pairEndpointNamesIdentity Refl
  pairBABirths Refl fixtureBAAnchors Refl pairSelectedInBA

||| Use the same historical extension as the two-presentation comparison;
||| a current-endpoint map alone would say nothing about the removed children.
public export
0 pairIndependentTapeRenaming : StableTapeRenaming pairInputs (retainedBirthChronologies (orchestrationSlots pairRosterInBA))
pairIndependentTapeRenaming = nativeStableTapeRenaming pairNames pairKeys pairAB pairBA pairInputs
  (retainedBirthChronologies (orchestrationSlots pairRosterInBA))
  (nativeLeftUnique licensedPairNormalFormInputs) (nativeRightUnique licensedPairNormalFormInputs)

private
0 pairRenamedAuditWord : map (renamedGuardAction (tapeNameBijection pairIndependentTapeRenaming)) pairNormalActions = pairNormalActions
pairRenamedAuditWord = fixedWord (tapeNameBijection pairIndependentTapeRenaming)
  (fixRoot (MkRegistrationGeneration 4 0) Here) (fixRoot (MkRegistrationGeneration 0 1) (There Here))
  (fixRoot (MkRegistrationGeneration 6 7) (There (There Here))) (fixRoot (MkRegistrationGeneration 2 15) (There (There (There Here))))
  (fixChild (MkRegistrationGeneration 5 3) Here Refl) (fixChild (MkRegistrationGeneration 1 11) (There Here) Refl)
  where
    0 fixRoot : (stamp : RegistrationGeneration Nat) -> Elem stamp (fixtureAnchors True) ->
      renameForward (tapeNameBijection pairIndependentTapeRenaming) (generationName stamp) = generationName stamp
    fixRoot stamp at = stableTapeKeepsLiteralRoot pairIndependentTapeRenaming stamp (replace {p = Elem stamp} (sym fixtureABAnchors) at)

    0 abSourceBirths : leftChronology (retainedBirthChronologies (orchestrationSlots pairRosterInBA)) = fixtureBirths True
    abSourceBirths = trans (nativeActivationScanWordUnique
      (leftChronologyScan (retainedBirthChronologies (orchestrationSlots pairRosterInBA)))
      (leftChronologyScan (retainedBirthChronologies (orchestrationSlots pairSharedRoster)))) pairABBirthScan

    0 fixChild : (stamp : RegistrationGeneration Nat) -> Elem stamp (birthStamps (fixtureBirths True)) ->
      generationName (generationForward (generatedGenerationBijection pairInputs) stamp) = generationName stamp ->
      renameForward (tapeNameBijection pairIndependentTapeRenaming) (generationName stamp) = generationName stamp
    fixChild stamp at fixed = trans (tapeBirthMapped pairIndependentTapeRenaming stamp
      (Right (replace {p = \births => Elem stamp (birthStamps births)} (sym abSourceBirths) at))) fixed

    0 fixedWord : (rho : NameBijection Nat) -> renameForward rho 4 = 4 -> renameForward rho 0 = 0 ->
      renameForward rho 6 = 6 -> renameForward rho 2 = 2 -> renameForward rho 5 = 5 -> renameForward rho 1 = 1 ->
      map (renamedGuardAction rho) pairNormalActions = pairNormalActions
    fixedWord rho four zero six two five one = rewrite four in rewrite zero in rewrite six in rewrite two in
      rewrite five in rewrite one in Refl

||| Non-vacuity of independent-roster selection on the actual R214/R220
||| originals. Both sides are the normalizer's selected native actions,
||| not reconstructed words on a shared alphabet or hypothetical successes.
export
0 pairIndependentSelectedNativeWords :
  map (renamedGuardAction (tapeNameBijection pairIndependentTapeRenaming))
    (allNativeActions (certifiedTrace (checkedCommonExecution (checkedSelection (stableNativeCandidate pairSelectedInAB))))) =
  allNativeActions (certifiedTrace (checkedCommonExecution (checkedSelection (stableNativeCandidate pairSelectedInBA))))
pairIndependentSelectedNativeWords = trans
  (cong (map (renamedGuardAction (tapeNameBijection pairIndependentTapeRenaming))) pairSelectedNativeWordAB)
  (trans pairRenamedAuditWord (sym pairSelectedNativeWordBA))
