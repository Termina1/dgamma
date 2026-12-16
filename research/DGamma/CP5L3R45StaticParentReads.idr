module DGamma.CP5L3R45StaticParentReads

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R39ClosingParentCase
import DGamma.CP5L3R43BothClosingEquation
import DGamma.CP5L3R43PairedParentReadback
import DGamma.CP5L3R43ParentAtBirth
import DGamma.CP5L3R45StaticBirths
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce both actual pre-birth reads and the uniform parent equation.
||| The retained arm is already discharged by the readbacks. For two
||| closing births, use the actual static raw parent relation (not a
||| lifecycle relation) and transport the closing equation to the reads.
public export
0 l3r45StaticParentReads :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  {actorL, actorR : name} -> {cellL, cellR : Fiber name key value world error} ->
  (births : L3R45StaticBirths inputs actorL actorR cellL cellR) ->
  (readL : L3R43ParentAtBirth nameEq (staticBirthL births) **
   readR : L3R43ParentAtBirth nameEq (staticBirthR births) **
   generationForward (generatedGenerationBijection inputs) (parentBirthStamp readL) = parentBirthStamp readR)
l3r45StaticParentReads inputs alignedL alignedR births =
  case l3r43PairedParentReadback (endpointRenaming inputs)
    (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs))) alignedL alignedR
    (staticBirthL births) (staticBirthR births) (staticCurrentL births) (staticCurrentR births) (staticChildImage births) of
      (readL ** readR ** Left equation) => (readL ** readR ** equation)
      (readL ** readR ** Right closing) => (readL ** readR **
        fst (l3r43BothClosingEquation alignedL alignedR (staticBirthL births) (staticBirthR births) readL readR closing)
          (closingParentNecessaryForward closing (rawImage (ownedLeft births) (ownedRight births) (parentObservation births))))
  where
    0 rawImage : {actualL, actualR : Parent name} ->
      actualL = ChildOf (rawParentL births) -> actualR = ChildOf (rawParentR births) ->
      ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) actualL actualR ->
      renameForward (currentNameBijection (endpointRenaming inputs)) (rawParentL births) = rawParentR births
    rawImage Refl Refl (ChildrenRelated exact) = exact
