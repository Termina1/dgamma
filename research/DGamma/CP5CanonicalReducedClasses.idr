module DGamma.CP5CanonicalReducedClasses

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalControlSites
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalReducedControls
import DGamma.CP5CanonicalReducedControlClasses
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5CanonicalEpisodeRoster
import DGamma.CP5CanonicalInterleavingDecode
import DGamma.CP5CanonicalLifecycleDecode
import DGamma.CP5CanonicalPhysicalClasses
import DGamma.CP5CanonicalReducedRoster
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13EndpointActiveSame
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5L3R47ActiveAtLookup
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5UniqueRawNameDeletion
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List

import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

export
0 reducedRootClassWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, end : SystemState name key value world error} -> {source : Transitions initial end} ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke source) ->
  classWord (classEquality @{ne}) fst rootClass (classedNativeWord ne (reducedTrace reduction)) = map (rootClass,) (rootProjection ne source)
reducedRootClassWord ne reduction = trans (nativeRootClassWord ne (reducedTrace reduction))
  (cong (map (rootClass,)) (sym (reducedRootProjection reduction)))

||| The complete class of a retained child has exactly the registration
||| label obtained from the accepted source scan.
export
0 retainedBirthClass : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, end : SystemState name key value world error} -> {source : Transitions initial end} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex source index events ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke source) ->
  UniqueRawNameInsertions name key world error value ne ke source ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  classWord (classEquality @{ne}) fst (birthClass (eventChild event)) (classedNativeWord ne (reducedTrace reduction)) =
    [(birthClass (eventChild event), OInsert (eventChild event) (ChildOf (eventParent event)) (eventComponent event))]
retainedBirthClass {name} {key} {world} {error} {value} ne ke protocol scan reduction unique event present =
  case retainedInputSurvivesReduction scan reduction event present of
    (birth ** _) => nativeBirthClassFromLocated ne (reducedTrace reduction)
      (uniqueInsertionsAfterReduction name key world error value ne ke protocol reduction unique) birth

||| Conversely a nonempty reduced child class authenticates a real retained
||| source scan row, not an arbitrary component with the same name.
export
0 reducedBirthClassCoverage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, end : SystemState name key value world error} -> (source : Transitions initial end) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex source index events ->
  CanonicalizationPremises name key world error value protocol ne ke source ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke source) ->
  UniqueRawNameInsertions name key world error value ne ke source -> (actor : name) ->
  Either (classWord (classEquality @{ne}) fst (birthClass actor) (classedNativeWord ne (reducedTrace reduction)) = [])
    (event : RegistrationEvent name key world error value **
      (Elem event events, eventChild event = actor,
       classWord (classEquality @{ne}) fst (birthClass actor) (classedNativeWord ne (reducedTrace reduction)) =
         [(birthClass actor, OInsert actor (ChildOf (eventParent event)) (eventComponent event))]))
reducedBirthClassCoverage {name} {key} {world} {error} {value} ne ke protocol source scan premises reduction unique actor =
  case nativeBirthClassCensus ne actor (reducedTrace reduction)
      (uniqueInsertionsAfterReduction name key world error value ne ke protocol reduction unique) of
    Left empty => Left empty
    Right (parent ** component ** (birth, exact)) =>
      case reducedBirthOriginInRetained ne ke protocol source scan premises reduction birth of
        (event ** (appears, childSame, parentSame, componentSame, _)) => Right (event ** (appears, childSame,
          trans exact (cong (\action => [(birthClass actor, action)])
            (cong2 (OInsert actor) (cong ChildOf (sym parentSame)) (sym componentSame)))))

private
0 supportKeptByReduction : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {protocol : RegistrationProtocol key value world error} ->
  {initial, end : SystemState name key value world error} -> {source : Transitions initial end} ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke source) ->
  ReplayInvariantBundle name key world error value protocol ne ke source -> (actor : name) ->
  isSupported @{ne} @{ke} actor end = isSupported @{ne} @{ke} actor (reducedFinal reduction)
supportKeptByReduction ne ke reduction replay actor = trans (replaySupportMatchesActive replay actor)
  (trans (l3r13EndpointActiveSame ne ke (cumulativeEndpoint reduction) actor)
    (sym (replaySupportMatchesActive (chainReplayCapital (reducedPremises reduction)) actor)))

export
0 reducedUnsupportedClassEmpty : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, end : SystemState name key value world error} -> {source : Transitions initial end} ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke source) ->
  ReplayInvariantBundle name key world error value protocol ne ke source -> (actor : name) -> isSupported @{ne} @{ke} actor end = False ->
  classWord (classEquality @{ne}) fst (activationClass actor) (classedNativeWord ne (reducedTrace reduction)) = []
reducedUnsupportedClassEmpty ne ke protocol reduction replay actor absent =
  trans (nativeLifecycleClassWord ne actor (reducedTrace reduction))
    (cong (map (activationClass actor,)) (noOwnedLifecycle ne actor
      (unsupportedTakesNoLifecycle (closingFreeTraceShapeSpike ne ke protocol (reducedTrace reduction) (reducedClosingFree reduction)
        (chainReplayCapital (reducedPremises reduction))) actor (trans (sym (supportKeptByReduction ne ke reduction replay actor)) absent))))

export
0 reducedActiveClassWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, end : SystemState name key value world error} -> {source : Transitions initial end} ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke source) ->
  (actor : name) -> (active : L3R65ActiveRow ne end actor) ->
  classWord (classEquality @{ne}) fst (activationClass actor) (classedNativeWord ne (reducedTrace reduction)) =
    map (activationClass actor,) (activationWord actor (componentProgram (activeComponent active)))
reducedActiveClassWord ne ke protocol reduction actor active = case reductionActiveRow ne reduction actor active of
  (MkL3R65ActiveRow component parent bit table undo view found ** same) =>
    trans (nativeLifecycleClassWord ne actor (reducedTrace reduction))
      (cong (map (activationClass actor,))
        (trans (decodeOpenLifecycle ne ke actor
          (supportedOpenEpisode (closingFreeTraceShapeSpike ne ke protocol (reducedTrace reduction) (reducedClosingFree reduction)
            (chainReplayCapital (reducedPremises reduction))) actor
            (trans (replaySupportMatchesActive (chainReplayCapital (reducedPremises reduction)) actor)
              (l3r47ActiveAtLookup ne (reducedFinal reduction) actor (MkFiber component parent bit table (Active undo view)) found)))
          component parent bit table undo view found)
          (cong (\chosen => activationWord actor (componentProgram chosen)) same)))

||| The canonical reference control alphabet and the actual reduced stream
||| have the same multiplicity of each retained generation's control kind.
||| No physical generated-control order is used to calculate the IDs.
export
0 reducedRetainedControlCount : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, end : SystemState name key value world error} -> (source : Transitions initial end) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex source index events ->
  (capital : ReplayInvariantBundle name key world error value protocol ne ke source) ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke source) ->
  UniqueRawNameInsertions name key world error value ne ke source ->
  (event : RegistrationEvent name key world error value) -> Elem event events -> (kind : Bool) ->
  length (nativeControlPositions ne kind (eventChild event) (reducedTrace reduction)) =
  countControl ne kind (eventChildGeneration event)
    (referenceControlRows (retainedControlWord ne (birthStamps events) id (l3r13ControlRoster ne 0 [] source)))
reducedRetainedControlCount ne ke protocol source {events} scanned capital reduction unique event member kind =
  case retainedInputSurvivesReduction scanned reduction event member of
    (birth ** originalStamp) =>
      trans (nativeControlMultiplicity ne kind (eventChild event) (reducedTrace reduction))
        (trans (cong (kindMultiplicity kind) (sym (retainedControlsSurviveReduction ne ke protocol reduction unique (eventChild event) birth)))
          (trans (sym (nativeControlMultiplicity ne kind (eventChild event) source))
            (trans (cong length (knownChildControlSites ne ke source (replayAligned capital) (replayInitialEmpty capital) unique
              kind (eventChild event) (canonicalToOriginal (cumulativeRegistrationAccounting reduction) birth)))
              (trans (cong (\stamp => length (stampedControlPositions ne kind stamp (l3r13ControlRoster ne 0 [] source))) originalStamp)
                (trans (sym (retainedScanControlCount ne kind (eventChildGeneration event) (birthStamps events)
                    (stampOccurs member) (l3r13ControlRoster ne 0 [] source)))
                  (sym (referenceControlCount ne kind (eventChildGeneration event)
                    (retainedControlWord ne (birthStamps events) id (l3r13ControlRoster ne 0 [] source)))))))))

export
0 reducedRetainedControlClass : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, end : SystemState name key value world error} -> (source : Transitions initial end) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex source index events ->
  (capital : ReplayInvariantBundle name key world error value protocol ne ke source) ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke source) ->
  UniqueRawNameInsertions name key world error value ne ke source ->
  (event : RegistrationEvent name key world error value) -> Elem event events -> (kind : Bool) ->
  classWord (classEquality @{ne}) fst (controlClass kind (eventChild event)) (classedNativeWord ne (reducedTrace reduction)) =
  replicate (countControl ne kind (eventChildGeneration event)
      (referenceControlRows (retainedControlWord ne (birthStamps events) id (l3r13ControlRoster ne 0 [] source))))
    (controlClass kind (eventChild event), generatedOrchestrationAction name key world error value kind (eventChild event))
reducedRetainedControlClass {name} {key} {world} {error} {value} ne ke protocol source scanned capital reduction unique event member kind =
  case retainedInputSurvivesReduction scanned reduction event member of
    (birth ** _) => trans (nativeChildControlClassWord ne ke (reducedTrace reduction)
      (replayAligned (chainReplayCapital (reducedPremises reduction))) (replayInitialEmpty capital)
      (uniqueInsertionsAfterReduction name key world error value ne ke protocol reduction unique) kind (eventChild event) birth)
      (cong (\count => replicate count (controlClass kind (eventChild event),
        generatedOrchestrationAction name key world error value kind (eventChild event)))
        (reducedRetainedControlCount ne ke protocol source scanned capital reduction unique event member kind))

export
0 reducedUnretainedControlClassEmpty : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, end : SystemState name key value world error} -> (source : Transitions initial end) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex source index events ->
  (premises : CanonicalizationPremises name key world error value protocol ne ke source) ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke source) ->
  (kind : Bool) -> (actor : name) -> ((event : RegistrationEvent name key world error value) -> Elem event events -> Not (eventChild event = actor)) ->
  classWord (classEquality @{ne}) fst (controlClass kind actor) (classedNativeWord ne (reducedTrace reduction)) = []
reducedUnretainedControlClassEmpty ne ke protocol source scanned premises reduction kind actor outside =
  noBirthEmptyControlClass ne ke (reducedTrace reduction) (replayAligned (chainReplayCapital (reducedPremises reduction)))
    (replayInitialEmpty (chainReplayCapital premises)) kind actor
    (\parent, component, birth => case reducedBirthOriginInRetained ne ke protocol source scanned premises reduction birth of
      (event ** (appears, same, _)) => outside event appears same)
