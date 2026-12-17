module DGamma.CP5ReachedProjectionPair

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCatalogRoster
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5ReachedProjectionInventory
import DGamma.CP5ReachedProjectionSource
import DGamma.CP5ReachedProjectionTape
import DGamma.CP5ReachedPruning
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Native right-reference seed and its two genuine input projections. The
||| order-free pairing belongs to the original input roster, not the replay.
public export
record ReachedPairProjection
  {name, key, world, error : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key}
  {initial, endL, endR : SystemState name key value world error}
  {left : Transitions initial endL} {right : Transitions initial endR}
  (protocol : RegistrationProtocol key value world error)
  (inputs : SameOrchestrationModuloGenerated ne ke left right) where
  constructor MkReachedPairProjection
  0 projectedGuardInputs : GuardInputRoster ne ke left right inputs
  0 projectedReferenceScan : ReachedPruneScan ne right (rightFinalIndex (generatedRegistrationTree inputs))
    (rightChronology (retainedBirthChronologies projectedGuardInputs))
  0 projectedReference : ReachedProjectionTape ne ke protocol (closingNames (rightFinalIndex (generatedRegistrationTree inputs))) Z right initial
  0 projectedExternalInputs : SameExternalOrchestration ne right (projectedTape projectedReference)
  0 projectedReferenceChildWord : projectedChildBirths (projectedSlots projectedReference) =
    map eventBirthAction (rightChronology (retainedBirthChronologies projectedGuardInputs))
  0 projectedReferenceControls : selectFlagged (map (chainRole A9Chain . slotRole) (projectedSlots projectedReference))
    (map slotAction (projectedSlots projectedReference)) = retainedGeneratedControls ne (closingNames (rightFinalIndex (generatedRegistrationTree inputs))) right

||| The authentic accepted historical correspondence supplies the right
||| classifier and A9 inventory. The projection independently executes it.
export
0 reachedPairProjection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> ReachedEpisodeInputs protocol inputs -> ReachedPairProjection protocol inputs
reachedPairProjection {name} {key} {world} {error} {value} {ne} {ke} {protocol} {initial} {endR} {left} {right} inputs physical =
  fromInputs (guardInputRoster ne left right inputs (physicalPaired physical))
  where
    0 finish : (roster : GuardInputRoster ne ke left right inputs) ->
      (scan : ReachedPruneScan ne right (rightFinalIndex (generatedRegistrationTree inputs)) (rightChronology (retainedBirthChronologies roster))) ->
      (seed : ReachedProjectionTape ne ke protocol (closingNames (rightFinalIndex (generatedRegistrationTree inputs))) Z right initial) ->
      ReachedPairProjection protocol inputs
    finish roster scan seed = MkReachedPairProjection roster scan seed
      (sameRootsFromProjection ne right (projectedTape seed) (sym (reachedReplayRoots (physicalRight physical) scan seed)))
      (reachedRetainedChildWord scan (reachedFresh (physicalRight physical)) (retainedOccurrences seed))
      (reachedRetainedControlWord ne ke (closingNames (rightFinalIndex (generatedRegistrationTree inputs))) (retainedOccurrences seed))

    0 fromScan : (roster : GuardInputRoster ne ke left right inputs) ->
      ReachedPruneScan ne right (rightFinalIndex (generatedRegistrationTree inputs)) (rightChronology (retainedBirthChronologies roster)) ->
      ReachedPairProjection protocol inputs
    fromScan roster scan = finish roster scan (projectReachedOriginal (physicalRight physical) scan)

    0 fromInputs : GuardInputRoster ne ke left right inputs -> ReachedPairProjection protocol inputs
    fromInputs roster = fromScan roster (MkReachedPruneScan (rightChronologyScan (retainedBirthChronologies roster))
      (deletedClassificationForcesRightScannerDiscardSpike ne (generatedGenerationBijection inputs)
        (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))
        (generationTraceCorrespondence (generatedRegistrationTree inputs))))

0 locateMap : {a, b : Type} -> (f : a -> b) -> (xs : List a) -> {y : b} -> Elem y (map f xs) ->
  (x : a ** (Elem x xs, f x = y))
locateMap f (_ :: _) Here = (_ ** (Here, Refl))
locateMap f (_ :: rest) (There later) = case locateMap f rest later of
  (x ** (member, exact)) => (x ** (There member, exact))

0 tabulateBirthEntries :
  {name, key, world, error : Type} -> {value : key -> Type} -> {protocol : RegistrationProtocol key value world error} ->
  (rows : List (GuardSlot name key world error value)) ->
  ((child, parent : name) -> (code : Component key value world error) -> Elem (OInsert child (ChildOf parent) code) (projectedChildBirths rows) ->
    List (CatalogEntry protocol code)) -> WordCatalogEntries protocol (map slotAction rows)
tabulateBirthEntries [] entry = ()
tabulateBirthEntries (MkGuardSlot _ _ (OInsert child (ChildOf parent) code) :: rest) entry =
  (entry child parent code Here, tabulateBirthEntries rest (\n, p, c, later => entry n p c (There later)))
tabulateBirthEntries (MkGuardSlot _ _ (OInsert _ Root _) :: rest) entry = ((), tabulateBirthEntries rest entry)
tabulateBirthEntries (MkGuardSlot _ _ (ORetire _) :: rest) entry = ((), tabulateBirthEntries rest entry)
tabulateBirthEntries (MkGuardSlot _ _ (ORemove _) :: rest) entry = ((), tabulateBirthEntries rest entry)
tabulateBirthEntries (MkGuardSlot _ _ (LBegin _) :: rest) entry = ((), tabulateBirthEntries rest entry)
tabulateBirthEntries (MkGuardSlot _ _ (LAdvance _) :: rest) entry = ((), tabulateBirthEntries rest entry)
tabulateBirthEntries (MkGuardSlot _ _ (LDivert _) :: rest) entry = ((), tabulateBirthEntries rest entry)
tabulateBirthEntries (MkGuardSlot _ _ (LLeave _) :: rest) entry = ((), tabulateBirthEntries rest entry)
tabulateBirthEntries (MkGuardSlot _ _ (LUnload _) :: rest) entry = ((), tabulateBirthEntries rest entry)

||| Both original native birth cuts contribute their actual typed permits.
||| No equality of the two source cursor tags is required; the newly
||| projected seed will additionally approve its own actual cuts.
export
0 reachedPairBirthCatalogue :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  ReachedEpisodeInputs protocol inputs -> (projection : ReachedPairProjection protocol inputs) ->
  WordCatalogEntries protocol (map slotAction (projectedSlots (projectedReference projection)))
reachedPairBirthCatalogue {name} {key} {world} {error} {value} {protocol} physical projection =
  tabulateBirthEntries (projectedSlots (projectedReference projection)) entries
  where
    0 childCode : {n, m, p, q : name} -> {a, b : Component key value world error} ->
      the (Action name key value world error) (OInsert n (ChildOf p) a) = OInsert m (ChildOf q) b -> a = b
    childCode Refl = Refl

    0 entries : (child, parent : name) -> (code : Component key value world error) ->
      Elem (OInsert child (ChildOf parent) code) (projectedChildBirths (projectedSlots (projectedReference projection))) ->
      List (CatalogEntry protocol code)
    entries child parent code member = case locateMap eventBirthAction (rightChronology (retainedBirthChronologies (projectedGuardInputs projection)))
      (replace {p = Elem (OInsert child (ChildOf parent) code)} (projectedReferenceChildWord projection) member) of
        (event ** (inWord, label)) => case rightGuardBirthAt (projectedGuardInputs projection) event inWord of
          (_ ** (leftCut, rightCut, matched)) =>
            [ replace {p = CatalogEntry protocol} (trans (matchedComponent matched) (childCode label))
                (catalogEntryAtRetainedBirth (reachedDiscipline (physicalLeft physical)) leftCut),
              replace {p = CatalogEntry protocol} (childCode label)
                (catalogEntryAtRetainedBirth (reachedDiscipline (physicalRight physical)) rightCut) ]
