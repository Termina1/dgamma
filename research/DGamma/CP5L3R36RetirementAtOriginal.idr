module DGamma.CP5L3R36RetirementAtOriginal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| One original resident row, with its exact live stamp and control
||| lookup. Its True consumer locates a same-stamp retirement on this
||| literal original tape, not merely an ORetire with the same raw actor.
public export
record L3R36RetirementAtOriginal
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key)
  {first, end : SystemState name key value world error} (tape : Transitions first end)
  (live : GenerationEnvironment name) (actor : name)
  (stamp : RegistrationGeneration name) (finalCell : Fiber name key value world error) where
  constructor MkL3R36RetirementAtOriginal
  0 retirementTapeAligned : AlignedTransitions name key world error value nameEq keyEq tape
  0 retirementTapeOrdinal : Nat
  0 retirementTapeScan : GenerationTraceScan nameEq Z [] tape retirementTapeOrdinal live
  0 retirementStampFound : lookupCurrentGeneration @{nameEq} actor live = Just stamp
  0 retirementCellFound : lookupFiber @{nameEq} actor (registry end) = Just finalCell
  0 locateWhenRetired : retired finalCell = True ->
    (packet : LocatedGeneratedOrchestration name key world error value nameEq tape **
      (generatedRemoval packet = False, generatedCurrent packet = stamp, generatedActor packet = actor))
