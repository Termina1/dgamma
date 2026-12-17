module DGamma.CP5L3R39ParentQueryCriterion

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R39ClosingParentCase
import DGamma.CP5L3R39NativeParentReadback
import Decidable.Equality

%default total
%unbound_implicits off

||| Expose the closing residue at exactly the ordinary endpoint parent
||| relation, not merely at an equality of names in a reconstructed row.
||| The retained result passes through unchanged.
public export
0 l3r39ParentQueryCriterion :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {history : RegistrationGenerationBijection name} -> {raw : NameBijection name} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {childL, parentL, childR, parentR : name} -> {componentL, componentR : Component key value world error} ->
  {birthL : LocatedGeneratedRegistration childL parentL componentL tapeL} ->
  {birthR : LocatedGeneratedRegistration childR parentR componentR tapeR} ->
  (query : L3R39NativeParentReadback nameEq history raw birthL birthR) ->
  Either (ParentRelatedBy raw (fiberParent (finalCellL query)) (fiberParent (finalCellR query)))
    (closing : L3R39ClosingParentCase nameEq history raw tapeL tapeR
      childL parentL childR parentR componentL componentR (registrationOrdinal birthL) (registrationOrdinal birthR) **
      ( (generationForward history (activationParentGeneration (deletedActivation (closureAtBirth (closingL closing)))) =
          activationParentGeneration (deletedActivation (closureAtBirth (closingR closing))) ->
        ParentRelatedBy raw (fiberParent (finalCellL query)) (fiberParent (finalCellR query))),
        (ParentRelatedBy raw (fiberParent (finalCellL query)) (fiberParent (finalCellR query)) ->
        generationForward history (activationParentGeneration (deletedActivation (closureAtBirth (closingL closing)))) =
          activationParentGeneration (deletedActivation (closureAtBirth (closingR closing)))) ))
l3r39ParentQueryCriterion {raw} {parentL} {parentR} query = case finalParentOutcome query of
  Left retained => Left retained
  Right closing => Right (closing **
    (\historic => relate (fst (closingParentCoordinates closing historic)),
     \related => closingParentNecessaryForward closing (forward (unframe related))))
  where
    0 relate : renameForward raw parentL = parentR ->
      ParentRelatedBy raw (fiberParent (finalCellL query)) (fiberParent (finalCellR query))
    relate image = replace {p = \rightParent => ParentRelatedBy raw (fiberParent (finalCellL query)) rightParent}
      (sym (finalOwnedR query)) (replace {p = \leftParent => ParentRelatedBy raw leftParent (ChildOf parentR)}
        (sym (finalOwnedL query)) (ChildrenRelated image))

    0 unframe : ParentRelatedBy raw (fiberParent (finalCellL query)) (fiberParent (finalCellR query)) ->
      ParentRelatedBy raw (ChildOf parentL) (ChildOf parentR)
    unframe related = replace {p = \rightParent => ParentRelatedBy raw (ChildOf parentL) rightParent}
      (finalOwnedR query) (replace {p = \leftParent => ParentRelatedBy raw leftParent (fiberParent (finalCellR query))}
        (finalOwnedL query) related)

    0 forward : ParentRelatedBy raw (ChildOf parentL) (ChildOf parentR) -> renameForward raw parentL = parentR
    forward (ChildrenRelated image) = image
