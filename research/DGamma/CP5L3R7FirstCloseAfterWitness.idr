module DGamma.CP5L3R7FirstCloseAfterWitness

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorClassify
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A later Unload rules out staying installed, even if a subsequent Begin
||| made the endpoint installed again. Select the first close of the current
||| installation, not merely the occurrence carried by the discard arm.
export
0 l3r7FirstCloseAfterWitness :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (parent : name) ->
  {first, end : SystemState name key value world error} ->
  (trace : Transitions first end) ->
  (0 aligned : AlignedTransitions name key world error value nameEq keyEq trace) ->
  (0 installed : installedAt @{nameEq} parent first = True) ->
  (0 laterClose : ActionOccurs (LUnload parent) trace) ->
  FirstClosingResult name key world error value nameEq keyEq parent trace
l3r7FirstCloseAfterWitness {name} {key} {world} {error} {value}
  nameEq keyEq parent trace aligned installed laterClose =
    case classifyInstalledContinuation nameEq keyEq parent trace aligned installed of
      ContinuationCloses result => result
      ContinuationStaysInstalled throughout => void (rejectClose throughout laterClose)
  where
    0 rejectClose : {start, stop : SystemState name key value world error} ->
      {suffix : Transitions start stop} ->
      InstalledTrace name key world error value nameEq keyEq parent suffix ->
      ActionOccurs (LUnload parent) suffix -> Void
    rejectClose (InstalledEnd _) occurs impossible
    rejectClose (InstalledStep {first = before} {middle = afterState}
        action tag checked rest _ tail) (ActionOccursHere _ _ exact) =
      case exact of
        Refl => impossibleBit (trans (sym (snd (snd
          (lUnloadBoundary nameEq keyEq parent before afterState tag
            (checkedActionProjects nameEq keyEq (LUnload parent) before afterState tag checked)))))
          (startInstalled tail))
      where
        0 impossibleBit : False = True -> Void
        impossibleBit Refl impossible

        0 startInstalled : {here, end : SystemState name key value world error} ->
          {remainder : Transitions here end} ->
          InstalledTrace name key world error value nameEq keyEq parent remainder ->
          installedAt @{nameEq} parent here = True
        startInstalled (InstalledEnd atStart) = atStart
        startInstalled (InstalledStep _ _ _ _ atStart _) = atStart
    rejectClose (InstalledStep _ _ _ _ _ tail) (ActionOccursLater _ _ later) =
      rejectClose tail later
