module DGamma.CP5L3R40ReturnedRetireNecessity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37ExactBirthDemand
import DGamma.CP5L3R37ExactBirthPair
import DGamma.CP5L3R37ForwardBirthCoordinate
import DGamma.CP5L3R37PairedGenerationScans
import DGamma.CP5L3R40ForwardBirthNecessity
import DGamma.CP5L3R40NativeRetireCriterion
import DGamma.CP5L3R40ReadReturnedOrdinary
import DGamma.CP5L3R40RetireAtStamp
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Necessity at the selected ordinary pair, on the supplied generation
||| image. The endpoint bit is a projection of the literal returned
||| ordinary constructor, not a premise or a global occurrence matcher.
public export
0 l3r40ReturnedRetireNecessity :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ConfluenceResult name key world error value protocol nameEq keyEq tapeL tapeR
    (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs)) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  (actor : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
  (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endL) = Just cell ->
  (parent : name) -> fiberParent cell = ChildOf parent ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (leftFinalGenerations (generatedRegistrationTree inputs))
    (leftDeletedGenerations (generatedRegistrationTree inputs)) actor endL) ->
  ( L3R40RetireAtStamp nameEq tapeL stamp ->
    L3R40RetireAtStamp nameEq tapeR (generationForward (generatedGenerationBijection inputs) stamp),
    L3R40RetireAtStamp nameEq tapeR (generationForward (generatedGenerationBijection inputs) stamp) ->
    L3R40RetireAtStamp nameEq tapeL stamp )
l3r40ReturnedRetireNecessity {name} {key} {world} {error} {value} {nameEq} {tapeL} {tapeR}
    inputs result alignedL alignedR actor stamp atSource cell found parent owned ordinary =
  case l3r40ForwardBirthNecessity inputs result alignedL alignedR actor stamp atSource cell found parent owned ordinary of
    pair => case l3r40ReadReturnedOrdinary inputs result actor cell found ordinary of
      (peer ** (peerFound, related)) => case l3r37PairedGenerationScans (generatedRegistrationTree inputs) of
        ((_ ** scanL), (_ ** scanR)) => replace
          {p = \selected =>
            ( L3R40RetireAtStamp nameEq tapeL selected ->
              L3R40RetireAtStamp nameEq tapeR (generationForward (generatedGenerationBijection inputs) selected),
              L3R40RetireAtStamp nameEq tapeR (generationForward (generatedGenerationBijection inputs) selected) ->
              L3R40RetireAtStamp nameEq tapeL selected )}
          (sym (sourceInsertionStamp pair))
          (fst (l3r40NativeRetireCriterion (generatedGenerationBijection inputs) scanL scanR alignedL alignedR
            (sourceInsertion pair) (peerInsertion pair) (trans atSource (cong Just (sourceInsertionStamp pair)))
            (peerInsertionCurrent pair)
            (trans (cong (generationForward (generatedGenerationBijection inputs)) (sym (sourceInsertionStamp pair)))
              (l3r37ForwardBirthCoordinate inputs actor stamp atSource ordinary pair))
            cell found peer peerFound) (bit related))
  where
    0 bit : {leftCell, rightCell : Fiber name key value world error} ->
      FiberRelatedBy (currentNameBijection (endpointRenaming inputs)) leftCell rightCell -> retired leftCell = retired rightCell
    bit (RenamedFibers _ _ _ _ _ _ _ _ _ same _) = same
