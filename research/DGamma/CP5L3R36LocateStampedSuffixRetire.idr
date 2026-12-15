module DGamma.CP5L3R36LocateStampedSuffixRetire

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionGenerationUnique
import DGamma.CP4DeletionWithdrawalCurrent
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R17LiveTail
import DGamma.CP5L3R17SameResidentStep
import DGamma.CP5L3R22ExtendLiveScan
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Reify a suffix retirement in the original tape. The same old final stamp
||| reflects at the physical source cut. Registry lookups along the checked
||| live tail preserve the actual generated parent from the starting cell.
public export
0 l3r36LocateStampedSuffixRetire :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, current, end : SystemState name key value world error} ->
  {whole : Transitions initial end} -> {rest : Transitions current end} ->
  {site, last : Nat} -> {live, finalLive : GenerationEnvironment name} ->
  (child, parent : name) -> (stamp : RegistrationGeneration name) ->
  (prior : Transitions initial current) -> appendTransitions prior rest = whole ->
  GenerationTraceScan nameEq Z [] prior site live ->
  GenerationTraceScan nameEq site live rest last finalLive ->
  LT (generationBirthOrdinal stamp) site -> lookupCurrentGeneration @{nameEq} child finalLive = Just stamp ->
  AlignedTransitions name key world error value nameEq keyEq rest -> L3R17LiveTail nameEq child rest ->
  (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} child (registry current) = Just cell -> fiberParent cell = ChildOf parent ->
  ActionOccurs (ORetire child) rest ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq whole **
    (generatedRemoval packet = False, generatedCurrent packet = stamp, generatedActor packet = child))
l3r36LocateStampedSuffixRetire {nameEq} {site} {last} {live} {finalLive} child parent stamp prior split beforeScan afterScan
  older finalStamp _ _ cell found generated (ActionOccursHere edge rest retires) =
    (MkLocatedGeneratedOrchestration child False
      (MkLocatedActionOccurrence _ _ prior edge rest retires split) cell parent found generated site live beforeScan stamp
      (currentGenerationAtScanStart nameEq child stamp site live
        (generationTraceScanPreservesUnique nameEq beforeScan UniqueNil) older (MoreTransitions edge rest) last finalLive afterScan finalStamp)
    ** (Refl, Refl, Refl))
l3r36LocateStampedSuffixRetire {nameEq} {keyEq} {current} child parent stamp prior split beforeScan
  (GenerationTraceScanStep _ rest nextScan) older finalStamp
  (AlignedStep {middle} action tag checked _ alignedTail)
  (L3R17LiveStep _ _ next nextFound presentLater) cell found generated (ActionOccursLater _ _ occurrence) =
    case l3r22ExtendLiveScan prior beforeScan (Fired nameEq keyEq action tag checked) rest of
      (extended ** (appended, _, stepped)) =>
        case l3r17SameResidentStep nameEq child (actionOwner action) (registry current) (registry middle)
          (systemRegistryUpdate (applyActionLocalUpdate nameEq keyEq action current middle tag
            (checkedActionProjects nameEq keyEq action current middle tag checked))) cell next found nextFound of
          (_, parentFrame) => l3r36LocateStampedSuffixRetire child parent stamp extended (trans appended split) stepped nextScan
            (lteSuccRight older) finalStamp alignedTail presentLater next nextFound (trans parentFrame generated) occurrence
