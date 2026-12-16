module DGamma.CP5L3R25FrameRetainedSuffix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R17SameResidentStep
import DGamma.CP5L3R22ExtendLiveScan
import DGamma.CP5L3R25FrameParentStamp
import DGamma.CP5L3R25OlderFinalCellAtCut
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow the final child's already-born stamp through an actual suffix.
||| Its successive real cells keep the birth fields. Those same cells
||| prevent removal of the parent's generation read at the starting cut.
public export
0 l3r25FrameRetainedSuffix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, current, end : SystemState name key value world error} ->
  {whole : Transitions initial end} -> {rest : Transitions current end} ->
  {site, last : Nat} -> {live, finalLive : GenerationEnvironment name} ->
  (child, parent : name) -> (childStamp, parentStamp : RegistrationGeneration name) ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  (prior : Transitions initial current) -> appendTransitions prior rest = whole ->
  GenerationTraceScan nameEq Z [] prior site live ->
  GenerationTraceScan nameEq site live rest last finalLive ->
  LT (generationBirthOrdinal childStamp) site ->
  lookupCurrentGeneration @{nameEq} child finalLive = Just childStamp ->
  lookupCurrentGeneration @{nameEq} parent live = Just parentStamp ->
  (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} child (registry current) = Just cell -> fiberParent cell = ChildOf parent ->
  (finalCell : Fiber name key value world error **
    ( lookupFiber @{nameEq} child (registry end) = Just finalCell,
      fiberComponent finalCell = fiberComponent cell,
      fiberParent finalCell = ChildOf parent,
      lookupCurrentGeneration @{nameEq} parent finalLive = Just parentStamp ))
l3r25FrameRetainedSuffix child parent childStamp parentStamp aligned prior split beforeScan GenerationTraceScanEnd
  earlier finalFound currentParent cell found owned = (cell ** (found, Refl, owned, currentParent))
l3r25FrameRetainedSuffix {name} {key} {world} {error} {value} {nameEq} {keyEq} {current} {site} {live}
  child parent childStamp parentStamp aligned prior split beforeScan (GenerationTraceScanStep {middle} edge rest nextScan)
  earlier finalFound currentParent cell found owned =
    case alignedAppendSplit prior (MoreTransitions edge rest)
      (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned) of
      (beforeAligned, AlignedStep op tag checked _ _) =>
        case currentFiberFromEmptyScan name key world error value nameEq keyEq prior site live
          beforeScan beforeAligned parent parentStamp currentParent of
          (parentCell ** parentFound) =>
            case l3r22ExtendLiveScan prior beforeScan (Fired nameEq keyEq op tag checked) rest of
              (extended ** (appended, _, extendedScan)) =>
                case l3r25OlderFinalCellAtCut extended rest
                  (fst (alignedAppendSplit extended rest
                    (replace {p = AlignedTransitions name key world error value nameEq keyEq}
                      (sym (trans appended split)) aligned)))
                  extendedScan nextScan child childStamp (lteSuccRight earlier) finalFound of
                  (nextCell ** nextFound) =>
                    case l3r17SameResidentStep nameEq child (actionOwner op) (registry current) (registry middle)
                      (systemRegistryUpdate (applyActionLocalUpdate nameEq keyEq op current middle tag
                        (checkedActionProjects nameEq keyEq op current middle tag checked))) cell nextCell found nextFound of
                      (stepComponent, stepParent) =>
                        case l3r25FrameRetainedSuffix child parent childStamp parentStamp aligned extended
                          (trans appended split) extendedScan nextScan (lteSuccRight earlier) finalFound
                          (l3r25FrameParentStamp nameEq keyEq child parent parentStamp site live current middle cell parentCell
                            found owned parentFound currentParent op tag (checkedActionProjects nameEq keyEq op current middle tag checked))
                          nextCell nextFound (trans stepParent owned) of
                          (finalCell ** (finalRead, finalComponent, finalParent, finalParentStamp)) =>
                            (finalCell ** (finalRead, trans finalComponent stepComponent, finalParent, finalParentStamp))
