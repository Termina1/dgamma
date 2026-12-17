module DGamma.CP5L3R24LocateStampedRemoval

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R17SameResidentStep
import DGamma.CP5L3R22ExtendLiveScan
import DGamma.CP5L3R23FirstStampedRemove
import DGamma.CP5L3R24FirstRemoveOrdinal
import DGamma.CP5L3R24StampedRemoveSource
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Grow the original empty-origin prefix up to the exact witnessed remove.
||| Every skipped edge has actual registry reads on both sides. The checked
||| local update therefore frames the source cell's original generated parent.
public export
0 l3r24LocateStampedRemoval :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, current, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {rest : Transitions current finalState} ->
  {site : Nat} -> {live : GenerationEnvironment name} ->
  (child, parent : name) -> (stamp : RegistrationGeneration name) ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  (prior : Transitions initial current) -> appendTransitions prior rest = whole ->
  transitionCount prior = site -> GenerationTraceScan nameEq Z [] prior site live ->
  (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} child (registry current) = Just cell -> fiberParent cell = ChildOf parent ->
  (removed : L3R23FirstStampedRemove nameEq child stamp site live rest) ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq whole **
    (generatedRemoval packet = True, generatedCurrent packet = stamp, generatedActor packet = child,
     generatedParent packet = parent,
     locatedActionOrdinal (generatedOccurrence packet) = l3r24FirstRemoveOrdinal removed))
l3r24LocateStampedRemoval {current} {finalState} {site} {live} child parent stamp aligned prior split count scanned
  cell found owned (L3R23RemoveHere {middle} edge rest currentStamp removes) =
    (MkLocatedGeneratedOrchestration child True
      (MkLocatedActionOccurrence current middle prior edge rest removes split)
      cell parent found owned site live scanned stamp currentStamp ** (Refl, Refl, Refl, Refl, count))
l3r24LocateStampedRemoval {name} {key} {world} {error} {value} {nameEq} {keyEq} {current} {whole} {site} {live}
  child parent stamp aligned prior split count scanned cell found owned (L3R23RemoveLater {middle} edge rest _ _ later) =
    case alignedAppendSplit prior (MoreTransitions edge rest)
      (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned) of
        (_, AlignedStep action tag checked _ _) =>
          case l3r22ExtendLiveScan prior scanned (Fired nameEq keyEq action tag checked) rest of
            (extended ** (appended, longer, afterScan)) =>
              case currentFiberFromEmptyScan name key world error value nameEq keyEq extended (S site)
                (advanceGenerationEnvironment @{nameEq} site action live) afterScan
                (fst (alignedAppendSplit extended rest
                  (replace {p = AlignedTransitions name key world error value nameEq keyEq}
                    (sym (trans appended split)) aligned))) child stamp (l3r24StampedRemoveSource later) of
                  (next ** nextFound) =>
                    case l3r17SameResidentStep nameEq child (actionOwner action) (registry current) (registry middle)
                      (systemRegistryUpdate (applyActionLocalUpdate nameEq keyEq action current middle tag
                        (checkedActionProjects nameEq keyEq action current middle tag checked)))
                      cell next found nextFound of
                        (_, parentFrame) => l3r24LocateStampedRemoval child parent stamp aligned extended
                          (trans appended split) (trans longer (cong S count)) afterScan next nextFound
                          (trans parentFrame owned) later
