module DGamma.CP5ReachedPairProgram

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R52ResolveSuccessfulEntries
import DGamma.CP5L3R52ViewProviderAt
import DGamma.CP5ReachedOwnProgram
import DGamma.CP5ReachedOriginalProgram
import DGamma.CP5ReachedNativeSeed
import DGamma.CP5ReachedAmbient
import DGamma.CP5TrivialAmbient
import DGamma.CP4RecoveryModelTrace
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Match both original open episodes by their successful committed key
||| reads. They run the same literal program and primitive inverse pushes
||| from empty seeds at the unchanged common ambient value.
export
0 reachedPairProgram :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, endL, endR : SystemState name key value world error} -> {tapeL : Transitions first endL} -> {tapeR : Transitions first endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} ->
  {component : Component key value world error} -> {parentL : Parent name} -> {bitL : Bool} ->
  {tableL : OwnedTable key value (componentProvisions component)} ->
  {undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {viewL : View name (dependencies (componentDependencies component))} ->
  (pair : L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  registryWellFormed @{nameEq} @{keyEq} first = True ->
  bindings (registry first) = [] -> TraceNoAmbientWrites tapeL -> TraceNoAmbientWrites tapeR ->
  ((wanted : key) -> (position : Elem wanted (dependencies (componentDependencies component))) -> (provided : value wanted **
    ( providerValueAt @{nameEq} @{keyEq} (l3r52ViewProviderAt viewL position) wanted endL = Just provided,
      providerValueAt @{nameEq} @{keyEq} (l3r52ViewProviderAt (peerUndoView pair) position) wanted endR = Just provided ))) ->
  (ownedValues tableL = ownedValues (peerUndoTable pair), undoL = peerStoredUndo pair)
reachedPairProgram {nameEq} {keyEq} {tapeL} {tapeR} {endL} {endR} {component} {viewL} {tableL} {undoL}
    pair alignedL alignedR valid empty silentL silentR entries =
  case l3r52ResolveSuccessfulEntries nameEq keyEq (dependencies (componentDependencies component)) endL endR viewL (peerUndoView pair) entries of
    (shared ** (readL, readR)) =>
      case readOriginalProgram (leftOriginalUndo pair) alignedL valid silentL of
        (capL ** (actualL, runL)) => case readOriginalProgram (rightOriginalUndo pair) alignedR valid silentR of
          (capR ** (actualR, runR)) =>
            sameRun (justInjective (trans (sym actualL) readL)) (justInjective (trans (sym actualR) readR))
              (trans (reachedNativeSeedEmpty (leftOriginalUndo pair) empty alignedL silentL)
                (sym (reachedNativeSeedEmpty (rightOriginalUndo pair) empty alignedR silentR)))
              (trans (reachedSegmentAmbient tapeL (identityOccurrenceEmbedding tapeL) silentL)
                (sym (reachedSegmentAmbient tapeR (identityOccurrenceEmbedding tapeR) silentR))) runL runR
  where
    0 sameRun : {capL, capR, shared : DepValues key value (dependencies (componentDependencies component))} ->
      capL = shared -> capR = shared ->
      ownedValues (nativeSeedTable (leftOriginalUndo pair)) = ownedValues (nativeSeedTable (rightOriginalUndo pair)) ->
      worldState endL = worldState endR ->
      runQuietProgram keyEq component capL (worldState endL) (componentProgram component)
        (ownedValues (nativeSeedTable (leftOriginalUndo pair))) id = Just (ownedValues tableL, undoL) ->
      runQuietProgram keyEq component capR (worldState endR) (componentProgram component)
        (ownedValues (nativeSeedTable (rightOriginalUndo pair))) id = Just (ownedValues (peerUndoTable pair), peerStoredUndo pair) ->
      (ownedValues tableL = ownedValues (peerUndoTable pair), undoL = peerStoredUndo pair)
    sameRun Refl Refl seeds ambient left right =
      let 0 paired = justInjective (trans (sym left) (trans
            (cong2 (\w, seed => runQuietProgram keyEq component shared w (componentProgram component) seed id) ambient seeds)
            right))
      in (cong fst paired, cong snd paired)
