module DGamma.CP5L3R41BackwardRetireNecessity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37ExactBirthDemand
import DGamma.CP5L3R37ExactBirthPair
import DGamma.CP5L3R37BackwardBirthCoordinate
import DGamma.CP5L3R37PairedGenerationScans
import DGamma.CP5L3R41BackwardBirthNecessity
import DGamma.CP5L3R40NativeRetireCriterion
import DGamma.CP5L3R41ReadReturnedBackward
import DGamma.CP5L3R40RetireAtStamp
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Necessity at the right-hand query, using the supplied historical preimage. The endpoint bit is a projection of the literal returned
||| ordinary constructor, not a premise or a global occurrence matcher.
public export
0 l3r41BackwardRetireNecessity :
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
  lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
  (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endR) = Just cell ->
  (parent : name) -> fiberParent cell = ChildOf parent ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (rightFinalGenerations (generatedRegistrationTree inputs))
    (rightDeletedGenerations (generatedRegistrationTree inputs)) actor endR) ->
  ( L3R40RetireAtStamp nameEq tapeR stamp ->
    L3R40RetireAtStamp nameEq tapeL (generationBackward (generatedGenerationBijection inputs) stamp),
    L3R40RetireAtStamp nameEq tapeL (generationBackward (generatedGenerationBijection inputs) stamp) ->
    L3R40RetireAtStamp nameEq tapeR stamp )
l3r41BackwardRetireNecessity {name} {key} {world} {error} {value} {nameEq} {tapeL} {tapeR}
    inputs result alignedL alignedR actor stamp atSource cell found parent owned ordinary =
  case l3r41BackwardBirthNecessity inputs result alignedL alignedR actor stamp atSource cell found parent owned ordinary of
    pair => case l3r41ReadReturnedBackward inputs result actor cell found ordinary of
      (peer ** (peerFound, related)) => case l3r37PairedGenerationScans (generatedRegistrationTree inputs) of
        ((_ ** scanL), (_ ** scanR)) =>
          case l3r37BackwardBirthCoordinate inputs actor stamp atSource ordinary pair of
            preimage => case trans (cong (generationForward (generatedGenerationBijection inputs)) (sym preimage))
              (generationRightInverse (generatedGenerationBijection inputs) stamp) of
                roundtrip => case fst (l3r40NativeRetireCriterion (generatedGenerationBijection inputs) scanL scanR alignedL alignedR
                  (peerInsertion pair) (sourceInsertion pair) (peerInsertionCurrent pair)
                  (trans atSource (cong Just (sourceInsertionStamp pair)))
                  (trans roundtrip (sourceInsertionStamp pair)) peer peerFound cell found) (bit related) of
                    (sendRight, sendLeft) =>
                      (\right => replace {p = L3R40RetireAtStamp nameEq tapeL} (sym preimage)
                        (sendLeft (replace {p = L3R40RetireAtStamp nameEq tapeR} (sym roundtrip) right)),
                       \left => replace {p = L3R40RetireAtStamp nameEq tapeR} roundtrip
                        (sendRight (replace {p = L3R40RetireAtStamp nameEq tapeL} preimage left)))
  where
    0 bit : {leftCell, rightCell : Fiber name key value world error} ->
      FiberRelatedBy (currentNameBijection (endpointRenaming inputs)) leftCell rightCell -> retired leftCell = retired rightCell
    bit (RenamedFibers _ _ _ _ _ _ _ _ _ same _) = same
