module DGamma.CP5CanonicalReverseInputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5UniqueRawNameInsertions
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 reverseGenerationMap : {name : Type} -> RegistrationGenerationBijection name -> RegistrationGenerationBijection name
reverseGenerationMap rho = MkRegistrationGenerationBijection
  (generationBackward rho) (generationForward rho) (generationRightInverse rho) (generationLeftInverse rho)

public export
0 reverseNameMap : {name : Type} -> NameBijection name -> NameBijection name
reverseNameMap rho = MkNameBijection (renameBackward rho) (renameForward rho) (renameRightInverse rho) (renameLeftInverse rho)

private
0 reverseGenerationEquation : {name : Type} -> (rho : RegistrationGenerationBijection name) ->
  {a, b : RegistrationGeneration name} -> generationForward rho a = b -> generationBackward rho b = a
reverseGenerationEquation rho {a} theMap = trans (sym (cong (generationBackward rho) theMap)) (generationLeftInverse rho a)

private
0 symmetricExternal : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {startL, startR, endL, endR : SystemState name key value world error} ->
  {left : Transitions startL endL} -> {right : Transitions startR endR} ->
  SameExternalOrchestration ne left right -> SameExternalOrchestration ne right left
symmetricExternal SameExternalOrchestrationEnd = SameExternalOrchestrationEnd
symmetricExternal (SkipLeftInternal edge rest internal later) = SkipRightInternal edge rest internal (symmetricExternal later)
symmetricExternal (SkipRightInternal edge rest internal later) = SkipLeftInternal edge rest internal (symmetricExternal later)
symmetricExternal (MatchExternalInput action edgeL restL rootL edgeR restR rootR labelL labelR later) =
  MatchExternalInput action edgeR restR rootR edgeL restL rootL labelR labelL (symmetricExternal later)

private
0 symmetricExternalBirths : {name, key, world, error : Type} -> {value : key -> Type} ->
  {startL, startR, endL, endR : SystemState name key value world error} ->
  {left : Transitions startL endL} -> {right : Transitions startR endR} -> {siteL, siteR : Nat} ->
  {rho : RegistrationGenerationBijection name} -> ExternalRootBirthCorrespondence rho siteL left siteR right ->
  ExternalRootBirthCorrespondence (reverseGenerationMap rho) siteR right siteL left
symmetricExternalBirths ExternalRootBirthCorrespondenceEnd = ExternalRootBirthCorrespondenceEnd
symmetricExternalBirths (SkipLeftNonExternalRootBirth action edge rest same nonroot later) =
  SkipRightNonExternalRootBirth action edge rest same nonroot (symmetricExternalBirths later)
symmetricExternalBirths (SkipRightNonExternalRootBirth action edge rest same nonroot later) =
  SkipLeftNonExternalRootBirth action edge rest same nonroot (symmetricExternalBirths later)
symmetricExternalBirths {rho} (MatchExternalRootBirth edgeL restL edgeR restR labelL labelR same later) =
  MatchExternalRootBirth edgeR restR edgeL restL labelR labelL (reverseGenerationEquation rho same) (symmetricExternalBirths later)

private
0 inverseRegistrationEventMatch :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (renaming : RegistrationGenerationBijection name) ->
  (left, right : RegistrationEvent name key world error value) ->
  RegistrationEventMatch renaming left right ->
  RegistrationEventMatch (reverseGenerationMap renaming)
    right left
inverseRegistrationEventMatch renaming left right
  (MkRegistrationEventMatch component leftActivation rightActivation leftPresent
    rightPresent childGeneration parentGeneration position) =
      MkRegistrationEventMatch (sym component) rightActivation leftActivation
        rightPresent leftPresent
        (trans
          (sym (cong (generationBackward renaming) childGeneration))
          (generationLeftInverse renaming (eventChildGeneration left)))
        (trans
          (sym (cong (generationBackward renaming) parentGeneration))
          (generationLeftInverse renaming
            (activationParentGeneration leftActivation)))
        (sym position)

private
0 symmetricRegistrationTraceCorrespondence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  (renaming : RegistrationGenerationBijection name) ->
  {leftOrdinal : Nat} -> {leftIndex : RegistrationIndexState name} ->
  {leftFirst, leftFinal : SystemState name key value world error} ->
  {left : Transitions leftFirst leftFinal} ->
  {leftFinalIndex : RegistrationIndexState name} ->
  {rightOrdinal : Nat} -> {rightIndex : RegistrationIndexState name} ->
  {rightFirst, rightFinal : SystemState name key value world error} ->
  {right : Transitions rightFirst rightFinal} ->
  {rightFinalIndex : RegistrationIndexState name} ->
  {pendingLeft, pendingRight :
    List (RegistrationEvent name key world error value)} ->
  RegistrationTraceCorrespondence nameEq renaming leftOrdinal leftIndex left
    leftFinalIndex rightOrdinal rightIndex right rightFinalIndex pendingLeft
    pendingRight ->
  RegistrationTraceCorrespondence nameEq
    (reverseGenerationMap renaming)
    rightOrdinal rightIndex right rightFinalIndex leftOrdinal leftIndex left
    leftFinalIndex pendingRight pendingLeft
symmetricRegistrationTraceCorrespondence nameEq renaming
  RegistrationCorrespondenceEnd = RegistrationCorrespondenceEnd
symmetricRegistrationTraceCorrespondence nameEq renaming
  (SkipLeftNonRegistration action transition leftRest sameAction generated rest) =
    SkipRightNonRegistration action transition leftRest sameAction generated
      (symmetricRegistrationTraceCorrespondence nameEq renaming rest)
symmetricRegistrationTraceCorrespondence nameEq renaming
  (SkipRightNonRegistration action transition rightRest sameAction generated
    rest) =
      SkipLeftNonRegistration action transition rightRest sameAction generated
        (symmetricRegistrationTraceCorrespondence nameEq renaming rest)
symmetricRegistrationTraceCorrespondence nameEq renaming
  (DiscardLeftDeletedRegistration transition leftRest sameAction deleted rest) =
    DiscardRightDeletedRegistration transition leftRest sameAction deleted
      (symmetricRegistrationTraceCorrespondence nameEq renaming rest)
symmetricRegistrationTraceCorrespondence nameEq renaming
  (DiscardRightDeletedRegistration transition rightRest sameAction deleted
    rest) =
      DiscardLeftDeletedRegistration transition rightRest sameAction deleted
        (symmetricRegistrationTraceCorrespondence nameEq renaming rest)
symmetricRegistrationTraceCorrespondence nameEq renaming
  (QueueLeftGeneratedRegistration transition leftRest sameAction surviving rest) =
    QueueRightGeneratedRegistration transition leftRest sameAction surviving
      (symmetricRegistrationTraceCorrespondence nameEq renaming rest)
symmetricRegistrationTraceCorrespondence nameEq renaming
  (QueueRightGeneratedRegistration transition rightRest sameAction surviving
    rest) =
      QueueLeftGeneratedRegistration transition rightRest sameAction surviving
        (symmetricRegistrationTraceCorrespondence nameEq renaming rest)
symmetricRegistrationTraceCorrespondence nameEq renaming
  (MatchLeftWithPendingRight {child} {parent} {component} transition leftRest
    sameAction surviving rightPrefix rightEvent rightSuffix matched rest) =
      MatchRightWithPendingLeft transition leftRest sameAction surviving
        rightPrefix rightEvent rightSuffix
        (inverseRegistrationEventMatch renaming
          (registrationEventAt leftOrdinal leftIndex child parent component)
          rightEvent matched)
        (symmetricRegistrationTraceCorrespondence nameEq renaming rest)
symmetricRegistrationTraceCorrespondence nameEq renaming
  (MatchRightWithPendingLeft {child} {parent} {component} transition rightRest
    sameAction surviving leftPrefix leftEvent leftSuffix matched rest) =
      MatchLeftWithPendingRight transition rightRest sameAction surviving
        leftPrefix leftEvent leftSuffix
        (inverseRegistrationEventMatch renaming leftEvent
          (registrationEventAt rightOrdinal rightIndex child parent component)
          matched)
        (symmetricRegistrationTraceCorrespondence nameEq renaming rest)

private
0 reverseTree : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {startL, startR, endL, endR : SystemState name key value world error} ->
  {left : Transitions startL endL} -> {right : Transitions startR endR} -> {rho : RegistrationGenerationBijection name} ->
  RegistrationCorrespondenceByGeneration ne rho left right ->
  RegistrationCorrespondenceByGeneration ne (reverseGenerationMap rho) right left
reverseTree {ne} {rho} (MkRegistrationCorrespondenceByGeneration li ri tree) =
  MkRegistrationCorrespondenceByGeneration ri li (symmetricRegistrationTraceCorrespondence ne rho tree)

private
0 reverseCurrentMap : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {startL, startR, endL, endR : SystemState name key value world error} ->
  {left : Transitions startL endL} -> {right : Transitions startR endR} -> {rho : RegistrationGenerationBijection name} ->
  {tree : RegistrationCorrespondenceByGeneration ne rho left right} -> CurrentEndpointRenaming ne ke rho left right tree ->
  CurrentEndpointRenaming ne ke (reverseGenerationMap rho) right left (reverseTree tree)
reverseCurrentMap {ne} {rho} {tree = MkRegistrationCorrespondenceByGeneration li ri hist}
    (MkCurrentEndpointRenaming chi fixedL fixedR currentL currentR) =
  MkCurrentEndpointRenaming (reverseNameMap chi) fixedR fixedL currentR currentL

||| Exchange the actual source tapes, not the physical occurrence IDs of a
||| precomputed roster. Literal roots are still literal; the registration
||| and current-name maps are the inverses of those already accepted.
public export
0 reverseOrchestrationInputs : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {startL, startR, endL, endR : SystemState name key value world error} ->
  {left : Transitions startL endL} -> {right : Transitions startR endR} ->
  SameOrchestrationModuloGenerated ne ke left right -> SameOrchestrationModuloGenerated ne ke right left
reverseOrchestrationInputs (MkSameOrchestrationModuloGenerated rho ext anchors tree current) =
  MkSameOrchestrationModuloGenerated (reverseGenerationMap rho) (symmetricExternal ext) (symmetricExternalBirths anchors)
    (reverseTree tree) (reverseCurrentMap current)

public export
0 reversePairedControls : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {rho : RegistrationGenerationBijection name} ->
  GeneratedOrchestrationPaired name key world error value ne left right rho ->
  GeneratedOrchestrationPaired name key world error value ne right left (reverseGenerationMap rho)
reversePairedControls (MkGeneratedOrchestrationPaired go back goKind goGeneration backKind backGeneration leftInv rightInv) =
  MkGeneratedOrchestrationPaired back go backKind backGeneration goKind goGeneration rightInv leftInv

public export
0 reverseEpisodeInputs : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {protocol : RegistrationProtocol key value world error} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> NativeEpisodeInputs protocol inputs ->
  NativeEpisodeInputs protocol (reverseOrchestrationInputs inputs)
reverseEpisodeInputs (MkSameOrchestrationModuloGenerated _ _ _ _ _) (MkNativeEpisodeInputs left right freshL freshR controls) =
  MkNativeEpisodeInputs right left freshR freshL (reversePairedControls controls)

export
0 reverseMatchedRegistration : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> {a, b : RegistrationEvent name key world error value} ->
  RegistrationEventMatch (generatedGenerationBijection inputs) a b ->
  RegistrationEventMatch (generatedGenerationBijection (reverseOrchestrationInputs inputs)) b a
reverseMatchedRegistration (MkSameOrchestrationModuloGenerated rho _ _ _ _) {a} {b} matched = inverseRegistrationEventMatch rho a b matched

export
0 reverseEpisodeLeftReplay : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {protocol : RegistrationProtocol key value world error} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> (cap : NativeEpisodeInputs protocol inputs) ->
  nativeLeftReplay (reverseEpisodeInputs inputs cap) = nativeRightReplay cap
reverseEpisodeLeftReplay (MkSameOrchestrationModuloGenerated _ _ _ _ _) (MkNativeEpisodeInputs _ _ _ _ _) = Refl

export
0 reverseEpisodeRightReplay : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {protocol : RegistrationProtocol key value world error} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> (cap : NativeEpisodeInputs protocol inputs) ->
  nativeRightReplay (reverseEpisodeInputs inputs cap) = nativeLeftReplay cap
reverseEpisodeRightReplay (MkSameOrchestrationModuloGenerated _ _ _ _ _) (MkNativeEpisodeInputs _ _ _ _ _) = Refl

public export
0 reverseGeneratedControls : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  GeneratedOrchestrationPaired name key world error value ne left right (generatedGenerationBijection inputs) ->
  GeneratedOrchestrationPaired name key world error value ne right left (generatedGenerationBijection (reverseOrchestrationInputs inputs))
reverseGeneratedControls (MkSameOrchestrationModuloGenerated _ _ _ _ _) controls = reversePairedControls controls
||| Reversing the source orientation uses the inverse of the very same
||| accepted current-name map, rather than choosing a second name map.
export
0 reverseOrchestrationNames : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {startL, startR, endL, endR : SystemState name key value world error} ->
  {left : Transitions startL endL} -> {right : Transitions startR endR} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  currentNameBijection (endpointRenaming (reverseOrchestrationInputs inputs)) =
    reverseNameMap (currentNameBijection (endpointRenaming inputs))
reverseOrchestrationNames (MkSameOrchestrationModuloGenerated _ _ _
  (MkRegistrationCorrespondenceByGeneration _ _ _) (MkCurrentEndpointRenaming _ _ _ _ _)) = Refl

export
0 reverseEpisodeInputsReadback : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {protocol : RegistrationProtocol key value world error} -> (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (replayL : ReplayInvariantBundle name key world error value protocol ne ke left) ->
  (replayR : ReplayInvariantBundle name key world error value protocol ne ke right) ->
  (freshL : UniqueRawNameInsertions name key world error value ne ke left) -> (freshR : UniqueRawNameInsertions name key world error value ne ke right) ->
  (paired : GeneratedOrchestrationPaired name key world error value ne left right (generatedGenerationBijection inputs)) ->
  reverseEpisodeInputs inputs (MkNativeEpisodeInputs replayL replayR freshL freshR paired) =
  MkNativeEpisodeInputs replayR replayL freshR freshL (reverseGeneratedControls inputs paired)
reverseEpisodeInputsReadback (MkSameOrchestrationModuloGenerated _ _ _ _ _) replayL replayR freshL freshR paired = Refl
