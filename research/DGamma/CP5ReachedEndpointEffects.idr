module DGamma.CP5ReachedEndpointEffects

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP4RecoveryModelTrace
import DGamma.CP4Support
import DGamma.CP4SupportQuiescence
import DGamma.CP4SupportSolution
import DGamma.CP5AcceptedSupportTruthSpike
import DGamma.CP5L3R47ActiveAtLookup
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5L3R65ReadActiveRow
import DGamma.CP5ReachedAmbient
import DGamma.CP5ReachedEmptyRows
import DGamma.CP5ReachedEpisodeAlignment
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5ReachedRankedPair
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

export
0 reachedActiveAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ReachedEpisodeInputs protocol inputs -> (actor : name) ->
  supportedActiveAt @{nameEq} actor endL = supportedActiveAt @{nameEq}
    (renameForward (currentNameBijection (endpointRenaming inputs)) actor) endR
reachedActiveAgreement {name} {key} {world} {error} {value} {nameEq} {keyEq} {protocol}
    {endL} {endR} {tapeL} {tapeR} inputs cap actor =
  decide (supportedActiveAt @{nameEq} actor endL) Refl
  where
    0 forward : supportedActiveAt @{nameEq} actor endL = True ->
      supportedActiveAt @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) endR = True
    forward active = trans (sym (reachedSupportActive (physicalRight cap) _))
      (acceptedSupportedTruthForwardPaired name key world error value nameEq keyEq protocol tapeL tapeR inputs
        (physicalPaired cap) (reachedAligned (physicalLeft cap)) (reachedAligned (physicalRight cap))
        (reachedDiscipline (physicalLeft cap)) (reachedEmpty0 (physicalLeft cap))
        (reachedFresh (physicalLeft cap)) (reachedFresh (physicalRight cap)) actor
        (trans (reachedSupportActive (physicalLeft cap) actor) active))

    0 backward : supportedActiveAt @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) endR = True ->
      supportedActiveAt @{nameEq} actor endL = True
    backward active = replace {p = \n => supportedActiveAt @{nameEq} n endL = True}
      (renameLeftInverse (currentNameBijection (endpointRenaming inputs)) actor)
      (trans (sym (reachedSupportActive (physicalLeft cap) _))
        (acceptedSupportedTruthBackwardPaired name key world error value nameEq keyEq protocol tapeL tapeR inputs
          (physicalPaired cap) (reachedAligned (physicalLeft cap)) (reachedAligned (physicalRight cap))
          (reachedDiscipline (physicalRight cap)) (reachedEmpty0 (physicalLeft cap))
          (reachedFresh (physicalLeft cap)) (reachedFresh (physicalRight cap)) _
          (trans (reachedSupportActive (physicalRight cap) _) active)))

    0 decide : (b : Bool) -> supportedActiveAt @{nameEq} actor endL = b ->
      b = supportedActiveAt @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) endR
    decide True seen = sym (forward seen)
    decide False seen = other (supportedActiveAt @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) endR) Refl
      where
        0 other : (b : Bool) ->
          supportedActiveAt @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) endR = b -> False = b
        other False _ = Refl
        other True yes = void (uninhabited (trans (sym seen) (backward yes)))

export
0 quietInactive : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (state : SystemState name key value world error) ->
  quiet @{nameEq} @{keyEq} state = True -> (actor : name) ->
  supportedActiveAt @{nameEq} actor state = False -> installedAt @{nameEq} actor state = False
quietInactive {world} {error} {value} nameEq keyEq state ready actor inactive =
  inspect (lookupFiber @{nameEq} actor (registry state)) Refl
  where
    0 inspect : (cell : Maybe (Fiber name key value world error)) ->
      lookupFiber @{nameEq} actor (registry state) = cell -> installedAt @{nameEq} actor state = False
    inspect Nothing found = rewrite found in Refl
    inspect (Just cell@(MkFiber _ _ _ _ (Inactive _))) found = installedAtFound nameEq actor state cell found
    inspect (Just cell@(MkFiber _ _ _ _ (Active _ _))) found = void (uninhabited
      (trans (sym (l3r47ActiveAtLookup nameEq state actor cell found)) inactive))
    inspect (Just cell@(MkFiber _ _ _ _ (Reloading _ _ _))) found = void (uninhabited
      (quietFiberFromState nameEq keyEq state ready actor cell found))
    inspect (Just cell@(MkFiber _ _ _ _ (Unloading _ _ _))) found = void (uninhabited
      (quietFiberFromState nameEq keyEq state ready actor cell found))

export
0 reachedPairResult :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} ->
  ReachedEpisodeInputs protocol inputs -> (actor : name) ->
  (row : L3R65ActiveRow nameEq endL actor) ->
  (pair : L3R48OriginalUndoPair inputs actor (activeComponent row) (activeParent row)
    (activeBit row) (activeTable row) (activeUndo row) (activeView row)) ->
  (ownedValues (activeTable row) = ownedValues (peerUndoTable pair), activeUndo row = peerStoredUndo pair)
reachedPairResult {nameEq} {keyEq} {protocol} {tapeL} cap actor
    (MkL3R65ActiveRow component parent bit table undo view found) pair =
  case reachedRegistryProtocolRanked protocol nameEq keyEq (reachedEmptyWitness (physicalLeft cap))
      (registrationDisciplineProvenance protocol nameEq tapeL (reachedDiscipline (physicalLeft cap)))
      actor (MkFiber component parent bit table (Active undo view)) found of
    (rank ** ranked) => reachedRankedPair cap pair (S rank) ranked (LTESucc reflexive)

||| Native quiet endpoints actually have the same ordered rows under
||| ambient silence: inactive rows have recovered, and supported rows
||| execute their exact original local programs with stable dependencies.
||| No quotient law is needed for this stronger native observation.
export
0 reachedOriginalEffects :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ReachedEpisodeInputs protocol inputs ->
  L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs))
    (projectEffectState @{nameEq} endL) (projectEffectState @{nameEq} endR)
reachedOriginalEffects {name} {key} {world} {error} {value} {nameEq} {keyEq} {endL} {endR} {tapeL} {tapeR} inputs cap =
  MkL3R64MappedProjectedCut
    (trans (reachedSegmentAmbient tapeL (identityOccurrenceEmbedding tapeL) (reachedSilent (physicalLeft cap)))
      (sym (reachedSegmentAmbient tapeR (identityOccurrenceEmbedding tapeR) (reachedSilent (physicalRight cap)))))
    (\actor => inspect actor (supportedActiveAt @{nameEq} actor endL) Refl)
  where
    0 compareActive : (actor : name) -> (row : L3R65ActiveRow nameEq endL actor) ->
      (pair : L3R48OriginalUndoPair inputs actor (activeComponent row) (activeParent row)
        (activeBit row) (activeTable row) (activeUndo row) (activeView row)) ->
      bindings (effectTables (projectEffectState @{nameEq} endL) actor) =
      bindings (effectTables (projectEffectState @{nameEq} endR)
        (renameForward (currentNameBijection (endpointRenaming inputs)) actor))
    compareActive actor row pair =
      trans (cong bindings (projectedActorTable nameEq actor endL
        (MkFiber (activeComponent row) (activeParent row) (activeBit row) (activeTable row)
          (Active (activeUndo row) (activeView row))) (activeLookup row)))
        (trans (cong bindings (fst (reachedPairResult cap actor row pair)))
          (sym (cong bindings (projectedActorTable nameEq (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
            endR (MkFiber (activeComponent row) (peerUndoParent pair) (peerUndoBit pair) (peerUndoTable pair)
              (Active (peerStoredUndo pair) (peerUndoView pair))) (originalUndoLookup (rightOriginalUndo pair))))))

    0 inspect : (actor : name) -> (on : Bool) -> supportedActiveAt @{nameEq} actor endL = on ->
      bindings (effectTables (projectEffectState @{nameEq} endL) actor) =
      bindings (effectTables (projectEffectState @{nameEq} endR)
        (renameForward (currentNameBijection (endpointRenaming inputs)) actor))
    inspect actor False seen = trans (reachedInactiveEntriesFromEmpty nameEq keyEq actor tapeL
        (reachedEmpty0 (physicalLeft cap)) (reachedAligned (physicalLeft cap)) (reachedSilent (physicalLeft cap))
        (quietInactive nameEq keyEq endL (reachedQuiet (physicalLeft cap)) actor seen))
      (sym (reachedInactiveEntriesFromEmpty nameEq keyEq (renameForward (currentNameBijection (endpointRenaming inputs)) actor) tapeR
        (reachedEmpty0 (physicalRight cap)) (reachedAligned (physicalRight cap)) (reachedSilent (physicalRight cap))
        (quietInactive nameEq keyEq endR (reachedQuiet (physicalRight cap)) _
          (trans (sym (reachedActiveAgreement inputs cap actor)) seen))))
    inspect actor True seen = case l3r65ReadActiveRow nameEq endL actor seen of
      row => compareActive actor row (reachedActiveEpisodePair inputs (physicalPaired cap)
        (reachedFresh (physicalLeft cap)) (reachedFresh (physicalRight cap)) (physicalLeft cap) (physicalRight cap) actor row)
