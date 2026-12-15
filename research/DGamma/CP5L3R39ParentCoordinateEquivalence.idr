module DGamma.CP5L3R39ParentCoordinateEquivalence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedDeletedOrchestration
import DGamma.CP5L3R24EmptyScanStampOwner
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Given both actual parent-stamp reads, the forward historical equation
||| is necessary and sufficient for the two raw coordinates. The left
||| parent cannot be vestigial because it has this actual child. The
||| historical-to-raw direction specifically needs the right scan's key
||| invariant; the converse uses just uniqueness of the lookup result.
public export
0 l3r39ParentCoordinateEquivalence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {history : RegistrationGenerationBijection name} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {tree : RegistrationCorrespondenceByGeneration nameEq history tapeL tapeR} -> {lastR : Nat} ->
  (current : CurrentEndpointRenaming nameEq keyEq history tapeL tapeR tree) ->
  GenerationTraceScan nameEq Z [] tapeR lastR (rightFinalGenerations tree) ->
  (childL, parentL, parentR : name) -> (cellL : Fiber name key value world error) ->
  lookupFiber @{nameEq} childL (registry endL) = Just cellL -> fiberParent cellL = ChildOf parentL ->
  (stampL, stampR : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} parentL (leftFinalGenerations tree) = Just stampL ->
  lookupCurrentGeneration @{nameEq} parentR (rightFinalGenerations tree) = Just stampR ->
  ( (generationForward history stampL = stampR ->
      (renameForward (currentNameBijection current) parentL = parentR,
       renameBackward (currentNameBijection current) parentR = parentL)),
    (renameForward (currentNameBijection current) parentL = parentR -> generationForward history stampL = stampR),
    (renameBackward (currentNameBijection current) parentR = parentL -> generationForward history stampL = stampR) )
l3r39ParentCoordinateEquivalence {nameEq} {history} {tree} {endL}
    current scanned childL parentL parentR cellL readL ownsL stampL stampR parentAtL parentAtR =
  case leftCurrentGenerationMapped current parentL stampL parentAtL of
    Left vestigial => void (noChildLookupParentDistinct nameEq parentL childL cellL (registry endL)
      (vestigialHasNoChild vestigial) readL ownsL)
    Right (mapped ** (exact, mappedAtR)) => connect mapped exact mappedAtR
  where
    0 connect : (mapped : RegistrationGeneration name) -> generationForward history stampL = mapped ->
      lookupCurrentGeneration @{nameEq} (renameForward (currentNameBijection current) parentL) (rightFinalGenerations tree) = Just mapped ->
      ( (generationForward history stampL = stampR ->
          (renameForward (currentNameBijection current) parentL = parentR,
           renameBackward (currentNameBijection current) parentR = parentL)),
        (renameForward (currentNameBijection current) parentL = parentR -> generationForward history stampL = stampR),
        (renameBackward (currentNameBijection current) parentR = parentL -> generationForward history stampL = stampR) )
    connect mapped exact mappedAtR = (both, toHistory,
      \backward => toHistory (trans (cong (renameForward (currentNameBijection current)) (sym backward))
        (renameRightInverse (currentNameBijection current) parentR)))
      where
        0 toHistory : renameForward (currentNameBijection current) parentL = parentR -> generationForward history stampL = stampR
        toHistory forward = trans exact (justInjective (trans (sym mappedAtR)
          (trans (cong (\owner => lookupCurrentGeneration @{nameEq} owner (rightFinalGenerations tree)) forward) parentAtR)))

        0 forwardOf : generationForward history stampL = stampR -> renameForward (currentNameBijection current) parentL = parentR
        forwardOf historic = trans (sym (l3r24EmptyScanStampOwner scanned _ mapped mappedAtR))
          (trans (cong generationName (trans (sym exact) historic)) (l3r24EmptyScanStampOwner scanned parentR stampR parentAtR))

        0 both : generationForward history stampL = stampR ->
          (renameForward (currentNameBijection current) parentL = parentR,
           renameBackward (currentNameBijection current) parentR = parentL)
        both historic = (forwardOf historic,
          trans (cong (renameBackward (currentNameBijection current)) (sym (forwardOf historic)))
            (renameLeftInverse (currentNameBijection current) parentL))
