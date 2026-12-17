module DGamma.CP5NativeCandidateEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5NativeCanonicalDomain
import DGamma.CP5NativeEndpointFrame
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5NativeEpisodeProjectedAlignment
import DGamma.CP5NativeReductionPruning
import DGamma.CP5O20WholeClosingJoinSpike
import DGamma.CP5VestigialPruning
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
0 candidateFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} -> (tape : Transitions initial finalState) ->
  (capital : ReplayInvariantBundle name key world error value protocol ne ke tape) ->
  NoClosingEpisodes name key world error value ne ke tape -> NativeEndpointFrame {protocol} {nameEq = ne} {keyEq = ke} tape
candidateFrame {name} {key} {world} {error} {value} ne ke protocol {finalState} tape capital noClose =
  MkNativeEndpointFrame finalState capital
    (MkCanonicalEndpointRelation [] [] (MkEffectStateRelated Refl (\_ => Refl))
      (\actor, _ => fiberControlMaybeReflexive (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry finalState)))
      (\_, none => void (uninhabited none)) (\_, none => void (uninhabited none)))
    (\_, none => void (uninhabited none)) absent
  where
    0 absent : (stamp : RegistrationGeneration name) ->
      DeletedGenerationClassification name key world error value ne tape stamp ->
      lookupFiber {name} {key} {world} {error} {value} @{ne} (generationName stamp) (registry finalState) = Nothing
    absent stamp classified = void (uninhabited
      (o20EveryDeletedGenerationSelected name key world error value protocol ne ke
        (the (DecEq (RegistrationGeneration name)) %search) tape tape (MkCanonicalizationPremises capital)
        (ClosingFreeDeletionDone tape) noClose stamp classified))

||| The actual Lemma-57 leaf pruning leaves every ordered owner row intact,
||| including the empty rows at the withdrawn names (lines 1783–1793).
export
0 nativePrunedRows :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {original, reached : SystemState name key value world error} ->
  (endpoint : CanonicalEndpointRelation name key world error value ne ke original reached) ->
  (pruned : PrunedRegistry name key world error value ne (endpointWithdrawnNames endpoint)
    (endpointWithdrawnNames endpoint) (registry original)) ->
  (actor : name) -> bindings (effectTables (projectEffectState @{ne} original) actor) =
    bindings (effectTables (projectEffectState {error} @{ne} (MkSystemState (worldState original) (prunedRegistry pruned))) actor)
nativePrunedRows {name} {key} {world} {error} {value} {ne} {original} {reached} endpoint pruned actor =
  case isElem @{ne} actor (endpointWithdrawnNames endpoint) of
    Yes withdrawn => trans (emptyBefore (endpointNamesWithdrawn endpoint actor withdrawn))
      (sym (atRow target Nothing (prunedMissing pruned actor withdrawn)))
    No kept => trans (atRow original (lookupFiber @{ne} actor (registry original)) Refl)
      (sym (atRow target (lookupFiber @{ne} actor (registry original)) (pruningLookupOutside (pruningSteps pruned) actor kept)))
  where
    0 target : SystemState name key value world error
    target = MkSystemState (worldState original) (prunedRegistry pruned)

    0 contents : Maybe (Fiber name key value world error) -> List (Binding key value)
    contents Nothing = []
    contents (Just cell) = bindings (ownedValues (fiberTable cell))

    0 atRow : (state : SystemState name key value world error) -> (found : Maybe (Fiber name key value world error)) ->
      lookupFiber @{ne} actor (registry state) = found ->
      bindings (effectTables (projectEffectState @{ne} state) actor) = contents found
    atRow state Nothing exact = rewrite exact in Refl
    atRow state (Just cell) exact = rewrite exact in Refl

    0 emptyBefore : WithdrawnNameResult ne actor original reached ->
      bindings (effectTables (projectEffectState @{ne} original) actor) = []
    emptyBefore (NameAlreadyAbsent absent _) = atRow original Nothing absent
    emptyBefore (VestigialNameWithdrawn cell found _ _ empty _) = trans (atRow original (Just cell) found) empty

||| Part (1)'s two observations for an original and a closing-free candidate.
||| The exact ambient and ordered rows are observed at the unpruned original;
||| the full runtime relation is on its actual Lemma-57 leaf pruning.
public export
record NativeCandidatePreserves
  {name, key, world, error : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key} {protocol : RegistrationProtocol key value world error}
  {initial, sourceEnd : SystemState name key value world error}
  {source : Transitions initial sourceEnd}
  (rho : NameBijection name) (selectedEnd : SystemState name key value world error)
  (reduction : ClosingFreeReduction name key world error value protocol ne ke source) where
  constructor MkNativeCandidatePreserves
  0 sourcePruning : NativeReductionPruning name key world error value ne ke sourceEnd
    (reducedFinal reduction) (cumulativeEndpoint reduction)
  0 prunedAgreement : SystemEquivalentByRenaming name key world error value ne ke
    rho (MkSystemState (worldState sourceEnd) (prunedRegistry (reductionPruned sourcePruning))) selectedEnd
  0 originalAgreement : L3R64MappedProjectedCut rho
    (projectEffectState @{ne} sourceEnd) (projectEffectState @{ne} selectedEnd)

private
0 sealCandidateEndpoint :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, sourceEnd, selectedEnd : SystemState name key value world error} ->
  (source : Transitions initial sourceEnd) ->
  CanonicalizationPremises name key world error value protocol ne ke source ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke source) ->
  (rho : NameBijection name) ->
  (0 exact : L3R64MappedProjectedCut rho (projectEffectState @{ne} sourceEnd) (projectEffectState @{ne} selectedEnd)) ->
  (0 controls : (actor : name) -> MaybeFiberRelatedBy rho
    (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry (reducedFinal reduction)))
    (lookupFiber {name} {key} {world} {error} {value} @{ne} (renameForward rho actor) (registry selectedEnd))) ->
  NativeCandidatePreserves rho selectedEnd reduction
sealCandidateEndpoint {name} {key} {world} {error} {value} ne ke protocol {sourceEnd} {selectedEnd}
    source premises reduction rho exact controls = MkNativeCandidatePreserves pruning prunedExact exact
  where
    0 pruning : NativeReductionPruning name key world error value ne ke sourceEnd
         (reducedFinal reduction) (cumulativeEndpoint reduction)
    pruning = nativeReductionPruning ne ke protocol source premises reduction

    0 read : (wanted : key) -> (a, b : CoeffectContext key value) -> bindings a = bindings b ->
      lookupBinding @{ke} wanted a = lookupBinding @{ke} wanted b
    read wanted (MkCoeffectContext entries _) (MkCoeffectContext others _) rows = cong (lookupEntries @{ke} wanted) rows

    0 leafPruned : SystemState name key value world error
    leafPruned = MkSystemState (worldState sourceEnd) (prunedRegistry (reductionPruned pruning))

    0 prunedExact : SystemEquivalentByRenaming name key world error value ne ke rho leafPruned selectedEnd
    prunedExact = MkSystemEquivalentByRenaming (cutAmbient exact)
      (\actor, wanted => read wanted (effectTables (projectEffectState @{ne} leafPruned) actor)
        (effectTables (projectEffectState @{ne} selectedEnd) (renameForward rho actor))
        (trans (sym (nativePrunedRows (cumulativeEndpoint reduction) (reductionPruned pruning) actor)) (cutRows exact actor)))
      (\actor => nativeControlTransport rho (reductionPrunedControls pruning actor) (controls actor)
        (fiberControlMaybeReflexive (lookupFiber {name} {key} {world} {error} {value} @{ne}
          (renameForward rho actor) (registry selectedEnd))))

||| Use the order-free Part (2) proof on the asymmetric frames: the actual
||| Lemma-72 withdrawal frame on the source, and zero withdrawals on the
||| closing-free selected tape. No endpoint equality is an input.
export
0 nativeCandidatePreservesEndpoint :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, sourceEnd, selectedEnd : SystemState name key value world error} ->
  (source : Transitions initial sourceEnd) -> (selected : Transitions initial selectedEnd) ->
  (inputs : SameOrchestrationModuloGenerated ne ke source selected) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke source) ->
  NoClosingEpisodes name key world error value ne ke selected ->
  NativeCandidatePreserves (currentNameBijection (endpointRenaming inputs)) selectedEnd reduction
nativeCandidatePreservesEndpoint ne ke protocol source selected inputs cap reduction noClose =
  sealCandidateEndpoint ne ke protocol source (MkCanonicalizationPremises (nativeLeftReplay cap)) reduction
    (currentNameBijection (endpointRenaming inputs)) (nativeOriginalProjectedCut inputs cap)
    (nativeFrameControls inputs cap
      (nativeReductionFrame ne ke protocol source (MkCanonicalizationPremises (nativeLeftReplay cap)) reduction (nativeLeftUnique cap))
      (candidateFrame ne ke protocol selected (nativeRightReplay cap) noClose))

||| The useful Part (1) specialization: only the reduced source needs to
||| have the candidate's inputs. Withdrawn generated controls need no peer.
||| Lemma 72 restores the exact original effects, and Lemma 57 gives the
||| control observation at the leaf-pruned original (lines 1783–1793,
||| 2262–2302). The map is the accepted map for the retained inputs alone.
export
0 nativeCandidateThroughReduction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, sourceEnd, selectedEnd : SystemState name key value world error} ->
  (source : Transitions initial sourceEnd) -> (selected : Transitions initial selectedEnd) ->
  CanonicalizationPremises name key world error value protocol ne ke source ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke source) ->
  (inputs : SameOrchestrationModuloGenerated ne ke (reducedTrace reduction) selected) ->
  NativeEpisodeInputs protocol inputs -> NoClosingEpisodes name key world error value ne ke selected ->
  NativeCandidatePreserves (currentNameBijection (endpointRenaming inputs)) selectedEnd reduction
nativeCandidateThroughReduction {name} {key} {world} {error} {value} ne ke protocol {sourceEnd} {selectedEnd}
    source selected premises reduction inputs retained noClose =
  sealCandidateEndpoint ne ke protocol source premises reduction rho
    (MkL3R64MappedProjectedCut (trans (ambientExact reductionEffects) (cutAmbient exact))
      (\actor => trans (tablesExact reductionEffects actor) (cutRows exact actor)))
    (nativeFrameControls inputs retained
      (candidateFrame ne ke protocol (reducedTrace reduction) (nativeLeftReplay retained) (reducedClosingFree reduction))
      (candidateFrame ne ke protocol selected (nativeRightReplay retained) noClose))
  where
    0 rho : NameBijection name
    rho = currentNameBijection (endpointRenaming inputs)

    0 reductionEffects : EffectStateRelated ke (projectEffectState @{ne} sourceEnd)
      (projectEffectState @{ne} (reducedFinal reduction))
    reductionEffects = endpointEffectsEquivalent (cumulativeEndpoint reduction)

    0 exact : L3R64MappedProjectedCut rho (projectEffectState @{ne} (reducedFinal reduction))
      (projectEffectState @{ne} selectedEnd)
    exact = nativeOriginalProjectedCut inputs retained

private
0 composeCandidateLifecycle : {name, key, world, error : Type} -> {value : key -> Type} ->
  {deps : List key} -> {provision : CoeffectSpec key} -> (ab, bc : NameBijection name) ->
  {a, b, c : Lifecycle key value world error name deps provision} ->
  LifecycleRelatedBy ab a b -> LifecycleRelatedBy bc b c -> LifecycleRelatedBy (composeNameBijection ab bc) a c
composeCandidateLifecycle _ _ (RenamedInactive x) (RenamedInactive y) = RenamedInactive (trans x y)
composeCandidateLifecycle ab bc (RenamedReloading {leftView} p f v) (RenamedReloading q g w) =
  RenamedReloading (trans p q) (\state => localStateRuntimeTransitive (f state) (g state))
    (trans (sym (mapFusion (renameForward bc) (renameForward ab) (viewProviders leftView)))
      (trans (cong (map (renameForward bc)) v) w))
composeCandidateLifecycle {error} ab bc (RenamedActive {leftView} f v) (RenamedActive g w) =
  RenamedActive {error} (\state => localStateRuntimeTransitive (f state) (g state))
    (trans (sym (mapFusion (renameForward bc) (renameForward ab) (viewProviders leftView)))
      (trans (cong (map (renameForward bc)) v) w))
composeCandidateLifecycle ab bc (RenamedUnloading {leftView} f v p) (RenamedUnloading g w q) =
  RenamedUnloading (\state => localStateRuntimeTransitive (f state) (g state))
    (trans (sym (mapFusion (renameForward bc) (renameForward ab) (viewProviders leftView)))
      (trans (cong (map (renameForward bc)) v) w)) (trans p q)

private
0 composeCandidateControl : {name, key, world, error : Type} -> {value : key -> Type} -> (ab, bc : NameBijection name) ->
  {a, b, c : Maybe (Fiber name key value world error)} ->
  MaybeFiberRelatedBy ab a b -> MaybeFiberRelatedBy bc b c -> MaybeFiberRelatedBy (composeNameBijection ab bc) a c
composeCandidateControl ab bc RenamedAbsent RenamedAbsent = RenamedAbsent
composeCandidateControl {name} {key} {world} {error} {value} ab bc
    (RenamedPresent (RenamedFibers ap bp ax bx at bt al bl parentsL bitL lifeL))
    (RenamedPresent (RenamedFibers _ cp _ cx _ ct _ cl parentsR bitR lifeR)) =
  RenamedPresent (RenamedFibers ap cp ax cx at ct al cl (parents parentsL parentsR) (trans bitL bitR)
    (composeCandidateLifecycle ab bc lifeL lifeR))
  where
    0 parents : {p, q, r : Parent name} -> ParentRelatedBy ab p q -> ParentRelatedBy bc q r ->
      ParentRelatedBy (composeNameBijection ab bc) p r
    parents RootsRelated RootsRelated = RootsRelated
    parents (ChildrenRelated p) (ChildrenRelated q) = ChildrenRelated (trans (cong (renameForward bc) p) q)

||| A single native candidate need only be decoded and compared in the
||| reference (right) namespace. The original order-free Part (2) comparison
||| transports both observations to the other original at the composed
||| Lemma-56 map. Withdrawn originals are never compared as if still live.
export
0 nativeCandidateOtherEndpoint :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, endL, endR, selectedEnd : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (reductionL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (reductionR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (rhoR : NameBijection name) -> NativeCandidatePreserves rhoR selectedEnd reductionR ->
  NativeCandidatePreserves (composeNameBijection (currentNameBijection (endpointRenaming inputs)) rhoR) selectedEnd reductionL
nativeCandidateOtherEndpoint {name} {key} {world} {error} {value} ne ke protocol {endL} {endR} {selectedEnd}
    left right inputs cap reductionL reductionR rhoR matchedR =
  sealCandidateEndpoint ne ke protocol left premisesL reductionL (composeNameBijection rho rhoR)
    (MkL3R64MappedProjectedCut (trans (cutAmbient exactOriginal) (cutAmbient (originalAgreement matchedR)))
      (\actor => trans (cutRows exactOriginal actor) (cutRows (originalAgreement matchedR) (renameForward rho actor))))
    controls
  where
    0 rho : NameBijection name
    rho = currentNameBijection (endpointRenaming inputs)

    0 premisesL : CanonicalizationPremises name key world error value protocol ne ke left
    premisesL = MkCanonicalizationPremises (nativeLeftReplay cap)

    0 premisesR : CanonicalizationPremises name key world error value protocol ne ke right
    premisesR = MkCanonicalizationPremises (nativeRightReplay cap)

    0 exactOriginal : L3R64MappedProjectedCut rho (projectEffectState @{ne} endL) (projectEffectState @{ne} endR)
    exactOriginal = nativeOriginalProjectedCut inputs cap

    0 controls : (actor : name) -> MaybeFiberRelatedBy (composeNameBijection rho rhoR)
      (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry (reducedFinal reductionL)))
      (lookupFiber {name} {key} {world} {error} {value} @{ne} (renameForward rhoR (renameForward rho actor)) (registry selectedEnd))
    controls actor = composeCandidateControl rho rhoR
      (nativeFrameControls inputs cap
        (nativeReductionFrame ne ke protocol left premisesL reductionL (nativeLeftUnique cap))
        (nativeReductionFrame ne ke protocol right premisesR reductionR (nativeRightUnique cap)) actor)
      (nativeControlTransport rhoR
        (fiberControlMaybeSymmetric (reductionPrunedControls (sourcePruning matchedR) (renameForward rho actor)))
        (renamedControls (prunedAgreement matchedR) (renameForward rho actor))
        (fiberControlMaybeReflexive (lookupFiber {name} {key} {world} {error} {value} @{ne}
          (renameForward rhoR (renameForward rho actor)) (registry selectedEnd))))
