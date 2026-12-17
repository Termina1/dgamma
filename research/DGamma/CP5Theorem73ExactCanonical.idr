module DGamma.CP5Theorem73ExactCanonical

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalReducedCatalogue
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalStableBirth
import DGamma.CP5CanonicalStableSlots
import DGamma.CP5ExactActivePrograms
import DGamma.CP5ExactCanonicalExecution
import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactLegalCuts
import DGamma.CP5ExactPhysicalInventory
import DGamma.CP5ExactPhysicalPrograms
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5ExactProjectSeed
import DGamma.CP5ExactProjectedAdvance
import DGamma.CP5ExactRetainedAccumulator
import DGamma.CP5ExactScannedSeed
import DGamma.CP5ExactSeedDeck
import DGamma.CP5ExactSeedPrefix
import DGamma.CP5ExactUniformNative
import DGamma.CP5ExactUniformSeed
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5ReachedProjectionDeck
import DGamma.CP5ReachedPruneInputs
import DGamma.CP5ReachedPruning
import DGamma.CP5Theorem73Exact
import DGamma.CP5Theorem73ExactPart1
import DGamma.CP5Theorem73Reached
import DGamma.Effects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Repaired native Theorem 73(1), exact Def. 19 and native exact recovery.
||| Scan the accepted originals, construct a physical closing-free seed,
||| and search its licensed, support-ranked retained deck. The result
||| exposes that source scan and the minimum on its very slots, with both
||| original endpoint observations. None is supplied by the caller.
export
0 theorem73CanonicalOrderFreeExact :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> ExactSupportInputs protocol inputs ->
  {sl, sr : name -> Type} ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  (ml : ExactPhysicalRealization ne ke left sl el) -> (mr : ExactPhysicalRealization ne ke right sr er) ->
  (obsL : ExactPhysicalObservation ml) -> (obsR : ExactPhysicalObservation mr) ->
  (uniform : ExactUniformNative ne ke left sl el) -> ExactSeedCoordinates ml uniform ->
  ((letter : L3R61Forward left) -> TotalNativeStep (forwardStep letter)) ->
  ExactIteratorPairwise name gamma sr er ->
  ExactCursorCompatible (currentNameBijection (endpointRenaming inputs)) ml mr ->
  ExactPairedUndo (currentNameBijection (endpointRenaming inputs)) ml mr ->
  encodePhysical ml initial = encodePhysical mr initial ->
  ((g : gamma) -> L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs)) (observePhysical obsL g) (observePhysical obsR g)) ->
  ExactCanonicalExecution {protocol} inputs
theorem73CanonicalOrderFreeExact {name} {key} {world} {error} {value} {ne} {ke} {protocol}
    left right inputs capital ml mr obsL obsR uniform sourceCoordinates headTotal lawsR cursor inverse origin coordinates =
  assemble (constructScannedUniformSeed ml obsL uniform sourceCoordinates headTotal physical (exactLeftPruneScan roster))
  where
    0 roster : GuardInputRoster ne ke left right inputs
    roster = guardInputRoster ne {ke} left right inputs (exactA9 capital)

    0 physical : ReachedPruneData ne ke protocol left
    physical = exactSourcePruningData ml obsL uniform (exactAlignedL capital) (exactDisciplineL capital)
      (exactStartWellFormed capital) (exactStartEmpty capital) (exactEndQuietL capital) (exactNoFailureL capital)
      (exactProvisionL capital) (exactUniqueL capital)

    0 paired : ReachedConfluenceResult inputs
    paired = theorem73ConfluenceOrderFreeExact left right inputs capital ml mr obsL obsR (nativeLaws uniform)
      lawsR cursor inverse origin coordinates

    0 assemble : (scanned : ExactScannedSeed {protocol} ml (leftFinalIndex (generatedRegistrationTree inputs))) ->
      ExactCanonicalExecution {protocol} inputs
    assemble scanned = MkExactCanonicalExecution roster (exactLeftPruneScan roster) scanned
      (bySlots (seedSlots (exactProjectedSeed (generatedSeed scanned))) Refl)
      where
        0 bySlots : (slots : List (GuardSlot name key world error value)) ->
          seedSlots (exactProjectedSeed (generatedSeed scanned)) = slots -> ExactRetainedMinimum {protocol} inputs
            (seedTracePrefix (exactProjectedSeed (generatedSeed scanned))) (leftChronology (retainedBirthChronologies roster))
            (seedSlots (exactProjectedSeed (generatedSeed scanned)))
        bySlots [] empty =
          let 0 word = exactScannedEmptyWord scanned empty in
          ExactEmptyMinimum empty word (exactEmptySeedEndpoints inputs paired word (generatedSeedEndpoint scanned) (generatedSeedScope scanned))
        bySlots (first :: tail) slots = case exactLeftScannedLicensedSeed roster physical (exactDisciplineR capital) scanned first tail slots of
          (table ** source) => ExactNonemptyMinimum first tail slots table source (exactCanonicalFromLicensedSeed inputs paired source
            (generatedSeedEndpoint scanned) (generatedSeedScope scanned) (exactScannedSeedFresh scanned (exactUniqueL capital))
            (exactStartWellFormed capital) (seedAlphabetInclusion (exactProjectedSeed (generatedSeed scanned))) uniform)
