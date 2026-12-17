module DGamma.CP5Theorem73Reached

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5ReachedEndpointEffects
import DGamma.CP5ReachedKeywiseEffects
import DGamma.CP5ReachedPrintedPremises
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5ReachedOrdinaryControls
import DGamma.CP5ReachedPruneInputs
import DGamma.CP5ReachedPrunedControls
import DGamma.CP5ReachedPrunedFrame
import DGamma.CP5ReachedPruning
import DGamma.CP5VestigialPruning
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 ReachedConfluenceResult :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  SameOrchestrationModuloGenerated nameEq keyEq left right -> Type
ReachedConfluenceResult {name} {key} {world} {error} {value} {nameEq} {keyEq} {finalL} {finalR} inputs =
  (pruneL : PrunedRegistry name key world error value nameEq
    (closingNames (leftFinalIndex (generatedRegistrationTree inputs)))
    (closingNames (leftFinalIndex (generatedRegistrationTree inputs))) (registry finalL) **
   pruneR : PrunedRegistry name key world error value nameEq
    (closingNames (rightFinalIndex (generatedRegistrationTree inputs)))
    (closingNames (rightFinalIndex (generatedRegistrationTree inputs))) (registry finalR) **
   (SystemEquivalentByRenaming name key world error value nameEq keyEq (currentNameBijection (endpointRenaming inputs))
      (MkSystemState (worldState finalL) (prunedRegistry pruneL))
      (MkSystemState (worldState finalR) (prunedRegistry pruneR)),
    L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs))
      (projectEffectState @{nameEq} finalL) (projectEffectState @{nameEq} finalR)))

||| Assemble the two paper observations using the actual leaf prunings.
||| The exact effect and retained native cursor comparison are independent
||| of how each family's iterator laws were proved.
export
0 reachedConfluenceWith :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  ReachedPruneInputs protocol inputs ->
  ReachedOrdinaryPair nameEq (currentNameBijection (endpointRenaming inputs)) finalL finalR ->
  L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs))
    (projectEffectState @{nameEq} finalL) (projectEffectState @{nameEq} finalR) -> ReachedConfluenceResult inputs
reachedConfluenceWith {name} {key} {world} {error} {value} {nameEq} {keyEq} {protocol}
    {finalL} {finalR} {left} {right} inputs cap ordinary exact =
  finish (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)))
  where
    0 compare :
      {eventsL, eventsR : List (RegistrationEvent name key world error value)} ->
      (pruneL : PrunedRegistry name key world error value nameEq
        (closingNames (leftFinalIndex (generatedRegistrationTree inputs)))
        (closingNames (leftFinalIndex (generatedRegistrationTree inputs))) (registry finalL)) ->
      (pruneR : PrunedRegistry name key world error value nameEq
        (closingNames (rightFinalIndex (generatedRegistrationTree inputs)))
        (closingNames (rightFinalIndex (generatedRegistrationTree inputs))) (registry finalR)) ->
      (scanL : ReachedPruneScan nameEq left (leftFinalIndex (generatedRegistrationTree inputs)) eventsL) ->
      (scanR : ReachedPruneScan nameEq right (rightFinalIndex (generatedRegistrationTree inputs)) eventsR) ->
      ReachedConfluenceResult inputs
    compare pruneL pruneR scanL scanR = (pruneL ** pruneR **
      (MkSystemEquivalentByRenaming (cutAmbient (exact))
        (\actor, keyAt => readLookup keyAt _ _
          (trans (sym (tablesExact (endpointEffectsEquivalent (reachedPruningEndpoint (pruneSourceL cap) scanL pruneL)) actor))
            (trans (cutRows (exact) actor)
              (tablesExact (endpointEffectsEquivalent (reachedPruningEndpoint (pruneSourceR cap) scanR pruneR))
                (renameForward (currentNameBijection (endpointRenaming inputs)) actor)))))
        (reachedFrameControls inputs cap ordinary
          (reachedPrunedFrame (pruneSourceL cap) scanL pruneL) (reachedPrunedFrame (pruneSourceR cap) scanR pruneR)),
        exact))
      where
        0 readLookup : (wanted : key) -> (a, b : CoeffectContext key value) -> bindings a = bindings b ->
          lookupBinding @{keyEq} wanted a = lookupBinding @{keyEq} wanted b
        readLookup wanted (MkCoeffectContext entries _) (MkCoeffectContext others _) rows =
          cong (lookupEntries @{keyEq} wanted) rows

    0 finish : L3R22PairedNativeScan nameEq (generatedGenerationBijection inputs) Z emptyRegistrationIndex
      left (leftFinalIndex (generatedRegistrationTree inputs)) Z emptyRegistrationIndex right
      (rightFinalIndex (generatedRegistrationTree inputs)) [] [] -> ReachedConfluenceResult inputs
    finish scans =
      compare (reachedClosingPruning (pruneSourceL cap) (leftScan scans))
        (reachedClosingPruning (pruneSourceR cap) (rightScan scans)) (leftScan scans) (rightScan scans)
      where
        0 leftScan : (native : L3R22PairedNativeScan nameEq (generatedGenerationBijection inputs) Z emptyRegistrationIndex
          left (leftFinalIndex (generatedRegistrationTree inputs)) Z emptyRegistrationIndex right
          (rightFinalIndex (generatedRegistrationTree inputs)) [] []) ->
          ReachedPruneScan nameEq left (leftFinalIndex (generatedRegistrationTree inputs)) (leftEvents native)
        leftScan native = MkReachedPruneScan (nativeLeft native)
          (deletedClassificationForcesLeftScannerDiscardSpike nameEq (generatedGenerationBijection inputs)
            (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))
            (generationTraceCorrespondence (generatedRegistrationTree inputs)))

        0 rightScan : (native : L3R22PairedNativeScan nameEq (generatedGenerationBijection inputs) Z emptyRegistrationIndex
          left (leftFinalIndex (generatedRegistrationTree inputs)) Z emptyRegistrationIndex right
          (rightFinalIndex (generatedRegistrationTree inputs)) [] []) ->
          ReachedPruneScan nameEq right (rightFinalIndex (generatedRegistrationTree inputs)) (rightEvents native)
        rightScan native = MkReachedPruneScan (nativeRight native)
          (deletedClassificationForcesRightScannerDiscardSpike nameEq (generatedGenerationBijection inputs)
            (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))
            (generationTraceCorrespondence (generatedRegistrationTree inputs)))

||| Native exact-recovery Thm. 73(2) with order-free A9. No replay is used:
||| close/restoration is read at the actual Unload; classified generations
||| license a leaf pruning; supported actors read actual committed rows
||| below them in rank. The two endpoint observations share one map.
export
0 theorem73ConfluenceOrderFreeSilent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  ReachedEpisodeInputs protocol inputs -> ReachedConfluenceResult inputs
theorem73ConfluenceOrderFreeSilent inputs cap =
  reachedConfluenceWith inputs
    (MkReachedPruneInputs (silentPruneData (physicalLeft cap)) (silentPruneData (physicalRight cap)) (physicalPaired cap))
    (reachedOriginalOrdinaryFiber inputs cap) (reachedOriginalEffects inputs cap)

public export
0 ReachedPrintedConfluenceResult :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  ((k : key) -> Equivalence (value k)) -> SameOrchestrationModuloGenerated nameEq keyEq left right -> Type
ReachedPrintedConfluenceResult {name} {key} {world} {error} {value} {nameEq} {keyEq} {finalL} {finalR} values inputs =
  (pruneL : PrunedRegistry name key world error value nameEq
    (closingNames (leftFinalIndex (generatedRegistrationTree inputs)))
    (closingNames (leftFinalIndex (generatedRegistrationTree inputs))) (registry finalL) **
   pruneR : PrunedRegistry name key world error value nameEq
    (closingNames (rightFinalIndex (generatedRegistrationTree inputs)))
    (closingNames (rightFinalIndex (generatedRegistrationTree inputs))) (registry finalR) **
   (SystemEquivalentByRenaming name key world error value nameEq keyEq (currentNameBijection (endpointRenaming inputs))
      (MkSystemState (worldState finalL) (prunedRegistry pruneL))
      (MkSystemState (worldState finalR) (prunedRegistry pruneR)),
    KeywiseEffectAgreement keyEq values (currentNameBijection (endpointRenaming inputs))
      (projectEffectState @{nameEq} finalL) (projectEffectState @{nameEq} finalR)))

||| Theorem 73(2) for the exact-recovery native calculus and the printed
||| Def. 60 family. Eq. (53) holds on the certified leaf-pruned registries;
||| the clarified effect-only result keeps exact ambient but observes each
||| bound table by Def. 33. Native exact local recovery makes the physical
||| endpoint proof stronger than needed here; it does not upgrade the
||| supplied paper independence to an exact arbitrary-origin replay law.
export
0 theorem73ConfluenceOrderFreePrinted :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (values : (k : key) -> Equivalence (value k)) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  ReachedEpisodeInputs protocol inputs ->
  PrintedTapeIndependent nameEq keyEq values left -> PrintedTapeIndependent nameEq keyEq values right ->
  ReachedPrintedConfluenceResult values inputs
theorem73ConfluenceOrderFreePrinted {keyEq} values inputs cap _ _ =
  case theorem73ConfluenceOrderFreeSilent inputs cap of
    (pruneL ** pruneR ** (controls, exact)) =>
      (pruneL ** pruneR ** (controls, keywiseFromExactRows keyEq values exact))
