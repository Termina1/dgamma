module DGamma.CP5L3R8AssessBlockedRow

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingYield
import DGamma.CP5L3R6BlockedDiscardOrigins
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R8AncestryAgreement
import DGamma.CP5L3R8AncestryStampConflict
import DGamma.CP5L3R8BlockedComponentControl
import DGamma.CP5L3R8BlockedCursorAccount
import DGamma.CP5L3R8BlockedEarlierAncestry
import DGamma.CP5L3R8BlockedParentMapDecision
import DGamma.CP5L3R8CatalogShape
import DGamma.CP5L3R8ClosedCursorPlacement
import DGamma.CP5L3R8CompareBlockedCursorAccount
import DGamma.CP5L3R8DiscardAncestry
import DGamma.CP5L3R8EarlierParentProgram
import DGamma.CP5L3R8GlobalBlockedEarlierAgreement
import DGamma.CP5L3R8ObservedSameParentProgram
import DGamma.CP5L3R8OpenBlockedRow
import DGamma.CP5L3R8OriginalBlockedCursorAccount
import DGamma.CP5L3R8YieldCursorAt
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Resolve a row only from original inputs and its actual blocked cell.
||| A deeper conflict rejects the global fixed-map target; unlike a local
||| conflict it need not reject this selected row on its own. Residual
||| catalog equality remains explicit and no slot index is used as a cast.
export
0 l3r8AssessBlockedRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)) ->
  (cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor) ->
  Either
    (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor)
    (Either
      (Not (SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq (generatedRegistrationTree inputs) (expectedBridgeBijection inputs)))
      (L3R8OpenBlockedRow name key world error value protocol nameEq keyEq inputs leftCapital rightCapital matched cell))
l3r8AssessBlockedRow {name} {key} {world} {error} {value} {nameEq} {keyEq} {protocol}
  {left} {right} {inputs} {leftCapital} {rightCapital} {actor} uniqueL uniqueR matched cell =
  case l3r8BlockedParentMapDecision uniqueL uniqueR cell of
    No conflict => Right (Left (\endpoint => conflict (fst (snd (l3r8BlockedComponentControl uniqueL uniqueR cell)
      (controlsModuloVestigial endpoint actor)))))
    Yes immediate => case l3r8BlockedEarlierAncestry uniqueL uniqueR cell of
      Right (Left conflict) => Right (Left (\endpoint => conflict (controlsModuloVestigial endpoint actor)))
      Right (Right (_, program)) => finish immediate Nothing (Just program) (l3r8OriginalBlockedCursorAccount uniqueL matched cell)
      Left (_, _, earlier) => case l3r8AncestryStampConflict earlier of
        Just conflict => Right (Left (\endpoint => conflict (l3r8GlobalBlockedEarlierAgreement uniqueL uniqueR cell earlier endpoint)))
        Nothing => case l3r8EarlierParentProgram uniqueL uniqueR cell earlier of
          Left conflict => Right (Left conflict)
          Right program => finish immediate (Just earlier) program (l3r8OriginalBlockedCursorAccount uniqueL matched cell)
  where
    Verdict : Type
    Verdict = Either
      (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor)
      (Either
        (Not (SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq (generatedRegistrationTree inputs) (expectedBridgeBijection inputs)))
        (L3R8OpenBlockedRow name key world error value protocol nameEq keyEq inputs leftCapital rightCapital matched cell))

    0 finish :
      (0 immediate : generationForward (generatedGenerationBijection inputs)
        (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell)))) =
        activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell)))) ->
      (0 earlier : Maybe (L3R8DiscardAncestry name key world error value nameEq left right (generatedGenerationBijection inputs)
        (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell))))
        (activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell)))))) ->
      (0 program : Maybe (fiberComponent (parentFiberAtYield (fst (l3r5BlockedClosingYield cell))) =
        fiberComponent (parentFiberAtYield (snd (l3r5BlockedClosingYield cell))))) ->
      (observation : L3R8BlockedCursorAccount name key world error value protocol nameEq keyEq inputs leftCapital rightCapital matched cell) ->
      Verdict
    finish immediate earlier program observation = case l3r8CompareBlockedCursorAccount observation of
      Left (Yes same) => Left (fst (l3r8BlockedComponentControl uniqueL uniqueR cell) (immediate, same))
      Left (No conflict) => Right (Left (\endpoint => conflict (snd (snd (l3r8BlockedComponentControl uniqueL uniqueR cell)
        (controlsModuloVestigial endpoint actor)))))
      Right (tags, rank, shape, pre, post) => Right (Right (MkL3R8OpenBlockedRow observation immediate earlier
        (map (\same => l3r8ObservedSameParentProgram observation same) program) tags rank shape pre post))
