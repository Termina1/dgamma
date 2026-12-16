module DGamma.CP5L3R19SiblingPatchedScope

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R18ClosingRow
import DGamma.CP5L3R18CrossedClosingSiblingRows
import DGamma.CP5L3R19ClosedClaims
import DGamma.CP5L3R19ComposedPatchScope
import DGamma.CP5L3R19ComposeRight
import DGamma.CP5L3R19RightPermutation
import DGamma.CP5L3R19SiblingPatchChecked
import DGamma.CP5L3R19SiblingPatchedMap
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Both patch scopes use the actual discarded stamps and registry rows
||| on the two original tapes, at the same swapped history as in B.
||| Unlike B, the raw map here is constructed by finite permutation.
public export
0 l3r19SiblingPatchedScope :
  ( ((actor : Nat) -> Either
      (renameForward l3r19SiblingPatchedMap actor = renameForward
        (currentNameBijection (endpointRenaming (DPair.fst (l3r12CrossedSameInputs False True)))) actor)
      ( L3R18ClosingRow (the (DecEq Nat) %search)
          (leftFinalGenerations (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs False True))))
          (leftDeletedGenerations (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs False True))))
          (DPair.fst (l3r7FixtureReach False)) actor,
        L3R18ClosingRow (the (DecEq Nat) %search)
          (rightFinalGenerations (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs False True))))
          (rightDeletedGenerations (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs False True))))
          (DPair.fst (l3r7FixtureReach True)) (renameForward l3r19SiblingPatchedMap actor))),
    ((actor : Nat) -> Either
      (renameBackward l3r19SiblingPatchedMap actor = renameBackward
        (currentNameBijection (endpointRenaming (DPair.fst (l3r12CrossedSameInputs False True)))) actor)
      ( L3R18ClosingRow (the (DecEq Nat) %search)
          (rightFinalGenerations (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs False True))))
          (rightDeletedGenerations (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs False True))))
          (DPair.fst (l3r7FixtureReach True)) actor,
        L3R18ClosingRow (the (DecEq Nat) %search)
          (leftFinalGenerations (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs False True))))
          (leftDeletedGenerations (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs False True))))
          (DPair.fst (l3r7FixtureReach False)) (renameBackward l3r19SiblingPatchedMap actor))) )
l3r19SiblingPatchedScope = observe (l3r12CrossedSameInputs False True)
  where
    0 observe : (seen : (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True))) **
        (generatedGenerationBijection inputs = snd l3r7SiblingRenamings,
         currentNameBijection (endpointRenaming inputs) = fst l3r7SiblingRenamings))) ->
      ( ((actor : Nat) -> Either
          (renameForward l3r19SiblingPatchedMap actor = renameForward
            (currentNameBijection (endpointRenaming (DPair.fst seen))) actor)
          ( L3R18ClosingRow (the (DecEq Nat) %search)
              (leftFinalGenerations (generatedRegistrationTree (DPair.fst seen)))
              (leftDeletedGenerations (generatedRegistrationTree (DPair.fst seen)))
              (DPair.fst (l3r7FixtureReach False)) actor,
            L3R18ClosingRow (the (DecEq Nat) %search)
              (rightFinalGenerations (generatedRegistrationTree (DPair.fst seen)))
              (rightDeletedGenerations (generatedRegistrationTree (DPair.fst seen)))
              (DPair.fst (l3r7FixtureReach True)) (renameForward l3r19SiblingPatchedMap actor))),
        ((actor : Nat) -> Either
          (renameBackward l3r19SiblingPatchedMap actor = renameBackward
            (currentNameBijection (endpointRenaming (DPair.fst seen))) actor)
          ( L3R18ClosingRow (the (DecEq Nat) %search)
              (rightFinalGenerations (generatedRegistrationTree (DPair.fst seen)))
              (rightDeletedGenerations (generatedRegistrationTree (DPair.fst seen)))
              (DPair.fst (l3r7FixtureReach True)) actor,
            L3R18ClosingRow (the (DecEq Nat) %search)
              (leftFinalGenerations (generatedRegistrationTree (DPair.fst seen)))
              (leftDeletedGenerations (generatedRegistrationTree (DPair.fst seen)))
              (DPair.fst (l3r7FixtureReach False)) (renameBackward l3r19SiblingPatchedMap actor))) )
    observe (inputs ** (_, fixed)) = case l3r18CrossedClosingSiblingRows False True
      (generatedRegistrationTree inputs) of
        (oneL, oneR, twoL, twoR) => case l3r19ComposedPatchScope (the (DecEq Nat) %search)
          (fst l3r7SiblingRenamings)
          {leftRow = L3R18ClosingRow (the (DecEq Nat) %search)
            (leftFinalGenerations (generatedRegistrationTree inputs))
            (leftDeletedGenerations (generatedRegistrationTree inputs))
            (DPair.fst (l3r7FixtureReach False))}
          {rightRow = L3R18ClosingRow (the (DecEq Nat) %search)
            (rightFinalGenerations (generatedRegistrationTree inputs))
            (rightDeletedGenerations (generatedRegistrationTree inputs))
            (DPair.fst (l3r7FixtureReach True))}
          [(1, 1), (2, 2)] l3r19SiblingPatchChecked [(oneL, oneR), (twoL, twoR)] of
            (left, right) =>
              ( \actor => case left actor of
                  Left same => Left (trans same (sym (cong (\map => renameForward map actor)
                    fixed)))
                  Right closing => Right closing,
                \actor => case right actor of
                  Left same => Left (trans same (sym (cong (\map => renameBackward map actor)
                    fixed)))
                  Right closing => Right closing )
