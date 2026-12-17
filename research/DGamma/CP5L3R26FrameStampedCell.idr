module DGamma.CP5L3R26FrameStampedCell

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R17SameResidentStep
import DGamma.CP5L3R26StampResidencePath
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Frame the literal component and parent from the own-stamp path.
||| No parent activity or generation assumption is needed: the resident
||| child's static parent field frames even across that parent's L-Unload.
public export
0 l3r26FrameStampedCell :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, end : SystemState name key value world error} ->
  {child : name} -> {stamp : RegistrationGeneration name} ->
  {site, last : Nat} -> {live, finalLive : GenerationEnvironment name} ->
  {tape : Transitions first end} ->
  {0 scanned : GenerationTraceScan nameEq site live tape last finalLive} ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  L3R26StampResidencePath child stamp scanned ->
  (startCell : Fiber name key value world error **
    ( lookupFiber @{nameEq} child (registry first) = Just startCell,
      (endCell : Fiber name key value world error **
        ( lookupFiber @{nameEq} child (registry end) = Just endCell,
          fiberComponent endCell = fiberComponent startCell, fiberParent endCell = fiberParent startCell )) ))
l3r26FrameStampedCell AlignedEnd (L3R26ResidentEnd cell _ found) = (cell ** (found, (cell ** (found, Refl, Refl))))
l3r26FrameStampedCell {nameEq} {keyEq} {first} {child}
  (AlignedStep {middle} op tag checked _ alignedTail) (L3R26ResidentStep _ _ current _ found residence) =
    case l3r26FrameStampedCell alignedTail residence of
      (next ** (nextFound, (endCell ** (endFound, componentLater, parentLater)))) =>
        case l3r17SameResidentStep nameEq child (actionOwner op) (registry first) (registry middle)
          (systemRegistryUpdate (applyActionLocalUpdate nameEq keyEq op first middle tag
            (checkedActionProjects nameEq keyEq op first middle tag checked))) current next found nextFound of
            (componentStep, parentStep) => (current ** (found,
              (endCell ** (endFound, trans componentLater componentStep, trans parentLater parentStep))))
