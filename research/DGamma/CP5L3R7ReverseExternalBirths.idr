module DGamma.CP5L3R7ReverseExternalBirths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3

%default total
%unbound_implicits off

||| Use the inverse of the SAME accepted generation bijection and the SAME
||| ordered native root word. Swapping the scans does not invent a root pair.
export
0 l3r7ReverseExternalBirths :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
  {mapping : RegistrationGenerationBijection name} -> {leftOffset, rightOffset : Nat} ->
  ExternalRootBirthCorrespondence mapping leftOffset left rightOffset right ->
  ExternalRootBirthCorrespondence
    (MkRegistrationGenerationBijection (generationBackward mapping) (generationForward mapping)
      (generationRightInverse mapping) (generationLeftInverse mapping)) rightOffset right leftOffset left
l3r7ReverseExternalBirths ExternalRootBirthCorrespondenceEnd = ExternalRootBirthCorrespondenceEnd
l3r7ReverseExternalBirths (SkipLeftNonExternalRootBirth action edge rest exact ordinary later) =
  SkipRightNonExternalRootBirth action edge rest exact ordinary (l3r7ReverseExternalBirths later)
l3r7ReverseExternalBirths (SkipRightNonExternalRootBirth action edge rest exact ordinary later) =
  SkipLeftNonExternalRootBirth action edge rest exact ordinary (l3r7ReverseExternalBirths later)
l3r7ReverseExternalBirths {mapping} {leftOffset}
  (MatchExternalRootBirth {root} leftEdge leftRest rightEdge rightRest leftExact rightExact mapped later) =
    MatchExternalRootBirth rightEdge rightRest leftEdge leftRest rightExact leftExact
      (trans (cong (generationBackward mapping) (sym mapped))
        (generationLeftInverse mapping (MkRegistrationGeneration root leftOffset)))
      (l3r7ReverseExternalBirths later)
