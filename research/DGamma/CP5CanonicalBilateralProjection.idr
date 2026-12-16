module DGamma.CP5CanonicalBilateralProjection

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalBilateralClassReadback
import DGamma.CP5CanonicalClassAlphabet
import DGamma.CP5CanonicalEpisodeRoster
import DGamma.CP5CanonicalPhysicalClasses
import DGamma.CP5CanonicalReducedClasses
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalStableRenaming
import DGamma.CP5CanonicalStableScope
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R47ActiveAtLookup
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5L3R65ReadActiveRow
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5UniqueRawNameInsertions
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
0 childInScan : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (events : List (RegistrationEvent name key world error value)) -> (actor : name) ->
  Either ((event : RegistrationEvent name key world error value) -> Elem event events -> Not (eventChild event = actor))
    (event : RegistrationEvent name key world error value ** (Elem event events, eventChild event = actor))
childInScan ne [] actor = Left (\_, none => void (uninhabited none))
childInScan ne (head :: rest) actor = case decEq @{ne} (eventChild head) actor of
  Yes exact => Right (head ** (Here, exact))
  No reject => case childInScan ne rest actor of
    Right (event ** (inTail, named)) => Right (event ** (There inTail, named))
    Left absent => Left (missing reject absent)
  where
    0 missing : Not (eventChild head = actor) ->
      ((event : RegistrationEvent name key world error value) -> Elem event rest -> Not (eventChild event = actor)) ->
      (event : RegistrationEvent name key world error value) -> Elem event (head :: rest) -> Not (eventChild event = actor)
    missing reject absent _ Here = reject
    missing reject absent event (There next) = absent event next

private
0 rawImageInjective : {name : Type} -> (renaming : NameBijection name) -> (a, b : name) ->
  renameForward renaming a = renameForward renaming b -> a = b
rawImageInjective renaming a b same = trans (sym (renameLeftInverse renaming a))
  (trans (cong (renameBackward renaming) same) (renameLeftInverse renaming b))

private
0 renamedChildRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))) ->
  (tapeMap : StableTapeRenaming inputs births) -> (x, y : RegistrationEvent name key world error value) ->
  Elem x (leftChronology births) -> Elem y (rightChronology births) -> RegistrationEventMatch (generatedGenerationBijection inputs) x y ->
  renameForward (tapeNameBijection tapeMap) (eventChild x) = eventChild y
renamedChildRow births tapeMap x y px py paired =
  trans (cong (renameForward (tapeNameBijection tapeMap)) (sym (eventStampOwnsChild (leftChronologyScan births) x px)))
    (trans (tapeBirthMapped tapeMap (eventChildGeneration x) (Right (stampOccurs px)))
      (trans (cong generationName (matchedChildGeneration paired)) (eventStampOwnsChild (rightChronologyScan births) y py)))

private
0 transportRetainedClass : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))) ->
  (tapeMap : StableTapeRenaming inputs births) -> (actor : name) ->
  Either (((event : RegistrationEvent name key world error value) -> Elem event (leftChronology births) -> Not (eventChild event = actor)),
         ((event : RegistrationEvent name key world error value) -> Elem event (rightChronology births) ->
           Not (eventChild event = renameForward (tapeNameBijection tapeMap) actor)))
    (x : RegistrationEvent name key world error value ** y : RegistrationEvent name key world error value **
      (Elem x (leftChronology births), Elem y (rightChronology births), eventChild x = actor,
       eventChild y = renameForward (tapeNameBijection tapeMap) actor, RegistrationEventMatch (generatedGenerationBijection inputs) x y))
transportRetainedClass {name} {key} {world} {error} {value} ne {inputs} births tapeMap actor = case childInScan ne (leftChronology births) actor of
  Left unknown => Left (unknown, noPeer unknown)
  Right (x ** (inside, named)) => case o20ChronologyLeftCovered (chronologyPairing births) x inside of
    (y ** (there, matched)) => (Right (x ** y ** (inside, there, named,
      trans (sym (renamedChildRow births tapeMap x y inside there matched)) (cong (renameForward (tapeNameBijection tapeMap)) named), matched)))
  where
    0 noPeer : ((event : RegistrationEvent name key world error value) -> Elem event (leftChronology births) -> Not (eventChild event = actor)) ->
      (event : RegistrationEvent name key world error value) -> Elem event (rightChronology births) ->
      Not (eventChild event = renameForward (tapeNameBijection tapeMap) actor)
    noPeer absent y py image = case o20ChronologyRightCovered (chronologyPairing births) y py of
      (x ** (px, matched)) => absent x px (rawImageInjective (tapeNameBijection tapeMap) (eventChild x) actor
        (trans (renamedChildRow births tapeMap x y px py matched) image))

private
0 absentBirthClass : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, final : SystemState name key value world error} -> (source : Transitions initial final) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex source index events ->
  CanonicalizationPremises name key world error value protocol ne ke source ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke source) ->
  UniqueRawNameInsertions name key world error value ne ke source -> (actor : name) ->
  ((event : RegistrationEvent name key world error value) -> Elem event events -> Not (eventChild event = actor)) ->
  nativeClassLabels ne (birthClass actor) (reducedTrace reduction) = []
absentBirthClass ne ke protocol source scan premises reduction unique actor absent =
  case reducedBirthClassCoverage ne ke protocol source scan premises reduction unique actor of
    Left empty => cong (map snd) empty
    Right (event ** (inside, named, _)) => void (absent event inside named)

public export
data RetainedInputClass = ChildInputBirth | ChildInputRetire | ChildInputRemove

public export
0 classForRetainedInput : {name : Type} -> RetainedInputClass -> name -> DecodeClass name
classForRetainedInput ChildInputBirth actor = birthClass actor
classForRetainedInput ChildInputRetire actor = controlClass False actor
classForRetainedInput ChildInputRemove actor = controlClass True actor

||| Exhaustive bilateral equality of every generated input class, including
||| the empty cases. The source pair may physically assign different birth
||| ordinals, and its matched generated controls may be in reverse order.
export
0 pairedReducedGeneratedProjection : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) -> (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))) ->
  (capital : NativeEpisodeInputs protocol inputs) ->
  (reductionL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (reductionR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (tapeMap : StableTapeRenaming inputs births) -> (class : RetainedInputClass) -> (actor : name) ->
  map (renamedGuardAction (tapeNameBijection tapeMap)) (nativeClassLabels ne (classForRetainedInput class actor) (reducedTrace reductionL)) =
    nativeClassLabels ne (classForRetainedInput class (renameForward (tapeNameBijection tapeMap) actor)) (reducedTrace reductionR)
pairedReducedGeneratedProjection {name} {key} {world} {error} {value} ne ke protocol left right inputs births capital reductionL reductionR tapeMap class actor =
  case transportRetainedClass ne births tapeMap actor of
    Left (absentL, absentR) => empty class absentL absentR
    Right (x ** y ** (insideL, insideR, leftRaw, rightRaw, match)) => rebase class x y leftRaw rightRaw
      (sameClass class x y insideL insideR match)
  where
    0 empty : (class : RetainedInputClass) ->
      ((event : RegistrationEvent name key world error value) -> Elem event (leftChronology births) -> Not (eventChild event = actor)) ->
      ((event : RegistrationEvent name key world error value) -> Elem event (rightChronology births) -> Not (eventChild event = renameForward (tapeNameBijection tapeMap) actor)) ->
      map (renamedGuardAction (tapeNameBijection tapeMap)) (nativeClassLabels ne (classForRetainedInput class actor) (reducedTrace reductionL)) =
      nativeClassLabels ne (classForRetainedInput class (renameForward (tapeNameBijection tapeMap) actor)) (reducedTrace reductionR)
    empty ChildInputBirth absentL absentR = trans
      (cong (map (renamedGuardAction (tapeNameBijection tapeMap))) (absentBirthClass ne ke protocol left (leftChronologyScan births)
        (MkCanonicalizationPremises (nativeLeftReplay capital)) reductionL (nativeLeftUnique capital) actor absentL))
      (sym (absentBirthClass ne ke protocol right (rightChronologyScan births) (MkCanonicalizationPremises (nativeRightReplay capital)) reductionR
        (nativeRightUnique capital) (renameForward (tapeNameBijection tapeMap) actor) absentR))
    empty ChildInputRetire absentL absentR = control False absentL absentR
      where
        0 control : (kind : Bool) ->
          ((event : RegistrationEvent name key world error value) -> Elem event (leftChronology births) -> Not (eventChild event = actor)) ->
          ((event : RegistrationEvent name key world error value) -> Elem event (rightChronology births) -> Not (eventChild event = renameForward (tapeNameBijection tapeMap) actor)) ->
          map (renamedGuardAction (tapeNameBijection tapeMap)) (nativeClassLabels ne (controlClass kind actor) (reducedTrace reductionL)) =
          nativeClassLabels ne (controlClass kind (renameForward (tapeNameBijection tapeMap) actor)) (reducedTrace reductionR)
        control kind absentL absentR = trans
          (cong (map (renamedGuardAction (tapeNameBijection tapeMap)) . map snd) (reducedUnretainedControlClassEmpty ne ke protocol left
            (leftChronologyScan births) (MkCanonicalizationPremises (nativeLeftReplay capital)) reductionL kind actor absentL))
          (sym (cong (map snd) (reducedUnretainedControlClassEmpty ne ke protocol right (rightChronologyScan births)
            (MkCanonicalizationPremises (nativeRightReplay capital)) reductionR kind (renameForward (tapeNameBijection tapeMap) actor) absentR)))
    empty ChildInputRemove absentL absentR = trans
      (cong (map (renamedGuardAction (tapeNameBijection tapeMap)) . map snd) (reducedUnretainedControlClassEmpty ne ke protocol left
        (leftChronologyScan births) (MkCanonicalizationPremises (nativeLeftReplay capital)) reductionL True actor absentL))
      (sym (cong (map snd) (reducedUnretainedControlClassEmpty ne ke protocol right (rightChronologyScan births)
        (MkCanonicalizationPremises (nativeRightReplay capital)) reductionR True (renameForward (tapeNameBijection tapeMap) actor) absentR)))

    0 sameClass : (class : RetainedInputClass) -> (x, y : RegistrationEvent name key world error value) ->
      Elem x (leftChronology births) -> Elem y (rightChronology births) -> RegistrationEventMatch (generatedGenerationBijection inputs) x y ->
      map (renamedGuardAction (tapeNameBijection tapeMap)) (nativeClassLabels ne (classForRetainedInput class (eventChild x)) (reducedTrace reductionL)) =
      nativeClassLabels ne (classForRetainedInput class (eventChild y)) (reducedTrace reductionR)
    sameClass ChildInputBirth x y px py match = bilateralReducedBirthWord ne ke protocol left right inputs births
      (MkCanonicalizationPremises (nativeLeftReplay capital)) (MkCanonicalizationPremises (nativeRightReplay capital))
      (nativeLeftUnique capital) (nativeRightUnique capital) reductionL reductionR tapeMap x y px py match
    sameClass ChildInputRetire x y px py match = bilateralReducedControlWord ne ke protocol left right inputs births (nativePaired capital)
      (nativeLeftReplay capital) (nativeRightReplay capital) (nativeLeftUnique capital) (nativeRightUnique capital) reductionL reductionR tapeMap x y px py match False
    sameClass ChildInputRemove x y px py match = bilateralReducedControlWord ne ke protocol left right inputs births (nativePaired capital)
      (nativeLeftReplay capital) (nativeRightReplay capital) (nativeLeftUnique capital) (nativeRightUnique capital) reductionL reductionR tapeMap x y px py match True

    0 rebase : (class : RetainedInputClass) -> (x, y : RegistrationEvent name key world error value) -> eventChild x = actor ->
      eventChild y = renameForward (tapeNameBijection tapeMap) actor ->
      map (renamedGuardAction (tapeNameBijection tapeMap)) (nativeClassLabels ne (classForRetainedInput class (eventChild x)) (reducedTrace reductionL)) =
      nativeClassLabels ne (classForRetainedInput class (eventChild y)) (reducedTrace reductionR) ->
      map (renamedGuardAction (tapeNameBijection tapeMap)) (nativeClassLabels ne (classForRetainedInput class actor) (reducedTrace reductionL)) =
      nativeClassLabels ne (classForRetainedInput class (renameForward (tapeNameBijection tapeMap) actor)) (reducedTrace reductionR)
    rebase class x y p q same = trans
      (cong (\owner => map (renamedGuardAction (tapeNameBijection tapeMap)) (nativeClassLabels ne (classForRetainedInput class owner) (reducedTrace reductionL))) (sym p))
      (trans same (cong (\owner => nativeClassLabels ne (classForRetainedInput class owner) (reducedTrace reductionR)) q))

||| The complete supported program projection also matches at every name,
||| including owners absent from support, under the same retained tape map.
export
0 pairedReducedLifecycleProjection : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) -> (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))) ->
  (capital : NativeEpisodeInputs protocol inputs) ->
  (reductionL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (reductionR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (tapeMap : StableTapeRenaming inputs births) -> (actor : name) ->
  map (renamedGuardAction (tapeNameBijection tapeMap)) (nativeClassLabels ne (activationClass actor) (reducedTrace reductionL)) =
    nativeClassLabels ne (activationClass (renameForward (tapeNameBijection tapeMap) actor)) (reducedTrace reductionR)
pairedReducedLifecycleProjection {name} {key} {world} {error} {value} ne ke protocol {finalL} {finalR} left right inputs births capital
    reductionL reductionR tapeMap actor = decide (isSupported @{ne} @{ke} actor finalL) Refl
  where
    0 image : name
    image = renameForward (tapeNameBijection tapeMap) actor

    0 preimage : name
    preimage = renameBackward (currentNameBijection (endpointRenaming inputs)) image

    0 activeSupport : (n : name) -> L3R65ActiveRow ne finalL n -> isSupported @{ne} @{ke} n finalL = True
    activeSupport n (MkL3R65ActiveRow component parent bit table undo view found) = trans (replaySupportMatchesActive (nativeLeftReplay capital) n)
      (l3r47ActiveAtLookup ne finalL n (MkFiber component parent bit table (Active undo view)) found)

    0 rejectedOnRight : isSupported @{ne} @{ke} actor finalL = False -> isSupported @{ne} @{ke} image finalR = True -> Void
    rejectedOnRight absent supports = contradict (nativeActiveFromRight inputs (nativePaired capital) (nativeLeftUnique capital) (nativeRightUnique capital)
      (nativeLeftReplay capital) (nativeRightReplay capital) image (l3r65ReadActiveRow ne finalR image
        (trans (sym (replaySupportMatchesActive (nativeRightReplay capital) image)) supports)))
      where
        0 contradict : L3R65ActiveRow ne finalL preimage -> Void
        contradict active = absurd (trans (sym absent) (trans (cong (\owner => isSupported @{ne} @{ke} owner finalL)
          (rawImageInjective (tapeNameBijection tapeMap) actor preimage (sym (trans
            (stableTapeMapOnSupport ne ke protocol left right inputs births (nativeLeftReplay capital) (nativeRightReplay capital)
              (nativeLeftUnique capital) reductionL tapeMap preimage active)
            (renameRightInverse (currentNameBijection (endpointRenaming inputs)) image))))) (activeSupport preimage active)))

    0 rightUnsupported : isSupported @{ne} @{ke} actor finalL = False -> isSupported @{ne} @{ke} image finalR = False
    rightUnsupported absent with (isSupported @{ne} @{ke} image finalR) proof seen
      rightUnsupported absent | False = Refl
      rightUnsupported absent | True = void (rejectedOnRight absent seen)

    0 decide : (candidate : Bool) -> isSupported @{ne} @{ke} actor finalL = candidate ->
      map (renamedGuardAction (tapeNameBijection tapeMap)) (nativeClassLabels ne (activationClass actor) (reducedTrace reductionL)) =
        nativeClassLabels ne (activationClass image) (reducedTrace reductionR)
    decide True supported = bilateralReducedActivationWord ne ke protocol left right inputs births (nativeLeftReplay capital) (nativeRightReplay capital)
      (nativeLeftUnique capital) reductionL reductionR tapeMap actor (pairedSupportedActivation inputs capital actor supported)
    decide False absent = trans (cong (map (renamedGuardAction (tapeNameBijection tapeMap)) . map snd)
      (reducedUnsupportedClassEmpty ne ke protocol reductionL (nativeLeftReplay capital) actor absent))
      (sym (cong (map snd) (reducedUnsupportedClassEmpty ne ke protocol reductionR (nativeRightReplay capital) image (rightUnsupported absent))))
