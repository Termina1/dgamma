module DGamma.R246ControlBirthReadback

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Evidence about an actual reached control cell, its sealed source cell,
||| and the registration of each cell's observed pre-control row. This is
||| not equality of function-valued fibers or a forcing-reason witness.
public export
record R246ControlBirthReadback
  (name, key, world, error : Type) (value : key -> Type) (nameEq : DecEq name)
  {initial, sourceEnd, targetEnd : SystemState name key value world error}
  {source : Transitions initial sourceEnd} {target : Transitions initial targetEnd}
  (map : ActionRegistrationReplayCorrespondence name key world error value source target)
  {action : Action name key value world error}
  (controlled : name) (reached : LocatedActionOccurrence action target) where
  constructor MkR246ControlBirthReadback
  controlOldRow : Fiber name key value world error
  controlNewRow : Fiber name key value world error
  0 controlOldFound : lookupFiber @{nameEq} controlled (registry (actionBeforeState (replayActionOrigin map reached))) = Just controlOldRow
  0 controlNewFound : lookupFiber @{nameEq} controlled (registry (actionBeforeState reached)) = Just controlNewRow
  controlOldBirth : LocatedActionOccurrence (OInsert controlled (fiberParent controlOldRow) (fiberComponent controlOldRow)) source
  controlNewBirth : LocatedActionOccurrence (OInsert controlled (fiberParent controlNewRow) (fiberComponent controlNewRow)) target
  0 controlImmutable : (fiberParent controlOldRow, fiberComponent controlOldRow) = (fiberParent controlNewRow, fiberComponent controlNewRow)
  0 controlForward : generationForward (replayGenerationRenaming map) (locatedRegistrationGeneration controlOldBirth) = locatedRegistrationGeneration controlNewBirth
  0 controlBackward : generationBackward (replayGenerationRenaming map) (locatedRegistrationGeneration controlNewBirth) = locatedRegistrationGeneration controlOldBirth
