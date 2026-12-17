module DGamma.CP5L3R26ReflectStampResidence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionGenerationUnique
import DGamma.CP4DeletionWithdrawalCurrent
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R22ExtendLiveScan
import DGamma.CP5L3R26StampResidencePath
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Reflect one old final stamp at every cut of its exact native suffix.
||| The growing prefix supplies both uniqueness and actual cell reflection.
public export
0 l3r26ReflectStampResidence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, current, end : SystemState name key value world error} ->
  {whole : Transitions initial end} -> {rest : Transitions current end} ->
  {site, last : Nat} -> {live, finalLive : GenerationEnvironment name} ->
  (child : name) -> (stamp : RegistrationGeneration name) ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  (prior : Transitions initial current) -> appendTransitions prior rest = whole ->
  GenerationTraceScan nameEq Z [] prior site live ->
  (scanned : GenerationTraceScan nameEq site live rest last finalLive) ->
  LT (generationBirthOrdinal stamp) site ->
  lookupCurrentGeneration @{nameEq} child finalLive = Just stamp ->
  L3R26StampResidencePath child stamp scanned
l3r26ReflectStampResidence {name} {key} {world} {error} {value} {nameEq} {keyEq} {site} {live}
  child stamp aligned prior split beforeScan GenerationTraceScanEnd earlier finalFound =
    case currentFiberFromEmptyScan name key world error value nameEq keyEq prior site live beforeScan
      (fst (alignedAppendSplit prior NoTransitions
        (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned)))
      child stamp finalFound of
        (cell ** found) => L3R26ResidentEnd cell finalFound found
l3r26ReflectStampResidence {name} {key} {world} {error} {value} {nameEq} {keyEq} {site} {last} {live} {finalLive}
  child stamp aligned prior split beforeScan (GenerationTraceScanStep edge rest next) earlier finalFound =
    atSource (currentGenerationAtScanStart nameEq child stamp site live
      (generationTraceScanPreservesUnique nameEq beforeScan UniqueNil) earlier
      (MoreTransitions edge rest) last finalLive (GenerationTraceScanStep edge rest next) finalFound)
  where
    0 atSource : lookupCurrentGeneration @{nameEq} child live = Just stamp ->
      L3R26StampResidencePath child stamp (GenerationTraceScanStep {ordinal = site} {live} edge rest next)
    atSource currentFound =
      case currentFiberFromEmptyScan name key world error value nameEq keyEq prior site live beforeScan
        (fst (alignedAppendSplit prior (MoreTransitions edge rest)
          (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned)))
        child stamp currentFound of
          (cell ** found) => case l3r22ExtendLiveScan prior beforeScan edge rest of
            (extended ** (appended, _, extendedScan)) => L3R26ResidentStep edge rest cell currentFound found
              (l3r26ReflectStampResidence child stamp aligned extended (trans appended split) extendedScan next
                (lteSuccRight earlier) finalFound)
