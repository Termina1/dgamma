module DGamma.CP5CanonicalKnownControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedDeletedOrchestration
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5GeneratedRetirementTransportSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R11ScanNativeGenerations
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13PacketRow
import DGamma.CP5L3R13ReadControlPacket
import DGamma.CP5R216OriginalRelease
import DGamma.CP5RetirementHistorySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
0 readControlSource : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {first, end : SystemState name key value world error} ->
  (trace : Transitions first end) -> AlignedTransitions name key world error value ne ke trace ->
  (kind : Bool) -> (actor : name) ->
  (control : LocatedActionOccurrence (generatedOrchestrationAction name key world error value kind actor) trace) ->
  (fiber : Fiber name key value world error **
    lookupFiber @{ne} actor (registry (actionBeforeState control)) = Just fiber)
readControlSource {name} {key} {world} {error} {value} ne ke trace aligned False actor control =
  retirementLocatedSource name key world error value ne ke trace aligned actor control
readControlSource ne ke trace aligned True actor control = case locatedRemoveSource ne ke trace aligned actor control of
  MkRemoveSourceView fiber found _ _ => (fiber ** found)

||| Every actual Retire or Remove of a known generated owner belongs to the
||| input scan at that birth's exact stamp. The source lookup, generated
||| parent and current generation are derived, not inferred from raw-name
||| agreement alone. The conclusion compares the physical ordinal as well.
export
0 controlAtKnownChildBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {first, end : SystemState name key value world error} ->
  (trace : Transitions first end) -> AlignedTransitions name key world error value ne ke trace ->
  bindings (registry first) = [] -> UniqueRawNameInsertions name key world error value ne ke trace ->
  (kind : Bool) -> (actor : name) -> {parent : name} -> {component : Component key value world error} ->
  (control : LocatedActionOccurrence (generatedOrchestrationAction name key world error value kind actor) trace) ->
  (birth : LocatedGeneratedRegistration actor parent component trace) ->
  Elem (locatedActionOrdinal control, kind, registrationGeneration birth) (l3r13ControlRoster ne 0 [] trace)
controlAtKnownChildBirth {name} {key} {world} {error} {value} ne ke trace aligned empty unique kind actor
    {parent} {component} control birth = case readControlSource ne ke trace aligned kind actor control of
  (fiber ** found) => case l3r11ScanNativeGenerations ne 0 [] (beforeActionOccurrence control) of
    (site ** live ** scan) => case currentDomainFromEmptyScan name key world error value ne ke (beforeActionOccurrence control) site live scan
        (alignedBeforePhysicalHit control aligned) empty actor fiber found of
      (stamp ** read) => package fiber found site live scan stamp read
  where
    0 parentFor : (fiber : Fiber name key value world error) ->
      lookupFiber @{ne} actor (registry (actionBeforeState control)) = Just fiber -> fiberParent fiber = ChildOf parent
    parentFor fiber found = cong fst (uniqueRawBirthMetadata name key world error value ne ke trace unique actor
      (fiberParent fiber) (ChildOf parent) (fiberComponent fiber) component
      (rawMetadataBirthAtPrefix name key world error value ne ke trace (beforeActionOccurrence control)
        (MoreTransitions (locatedTransition control) (afterActionOccurrence control)) (actionOccurrenceDecomposition control)
        (alignedBeforePhysicalHit control aligned) empty actor fiber found)
      (generatedRegistrationActionOccurrence birth))

    0 proveStamp : (packet : LocatedGeneratedOrchestration name key world error value ne trace) ->
      l3r13PacketRow packet = (locatedActionOrdinal control, kind, generatedCurrent packet) -> generatedActor packet = actor ->
      Elem (locatedActionOrdinal control, kind, registrationGeneration birth) (l3r13ControlRoster ne 0 [] trace)
    proveStamp packet row actorSame = replace {p = \entry => Elem entry (l3r13ControlRoster ne 0 [] trace)}
      (trans row (cong (\stamp => (locatedActionOrdinal control, kind, stamp))
        (generatedPacketMatchesCurrentBirth name key world error value ne ke trace unique packet actor actorSame (registrationGeneration birth)
          (MkCurrentGenerationBirth (ChildOf parent) component (generatedRegistrationActionOccurrence birth) Refl))))
      (l3r13ReadControlPacket ne trace packet)

    0 package : (fiber : Fiber name key value world error) ->
      (found : lookupFiber @{ne} actor (registry (actionBeforeState control)) = Just fiber) ->
      (site : Nat) -> (live : GenerationEnvironment name) -> GenerationTraceScan ne 0 [] (beforeActionOccurrence control) site live ->
      (stamp : RegistrationGeneration name) -> lookupCurrentGeneration @{ne} actor live = Just stamp ->
      Elem (locatedActionOrdinal control, kind, registrationGeneration birth) (l3r13ControlRoster ne 0 [] trace)
    package fiber found site live scan stamp read = proveStamp
      (MkLocatedGeneratedOrchestration actor kind control fiber parent found (parentFor fiber found) site live scan stamp read) Refl Refl

||| A control of a known generated owner cannot be a root command at the
||| exact checked source cut where the command occurs.
export
0 childControlNotRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {first, end : SystemState name key value world error} ->
  (trace : Transitions first end) -> AlignedTransitions name key world error value ne ke trace ->
  bindings (registry first) = [] -> UniqueRawNameInsertions name key world error value ne ke trace ->
  (kind : Bool) -> (actor : name) -> {parent : name} -> {component : Component key value world error} ->
  (control : LocatedActionOccurrence (generatedOrchestrationAction name key world error value kind actor) trace) ->
  LocatedGeneratedRegistration actor parent component trace ->
  rootCommand ne (actionBeforeState control) (generatedOrchestrationAction name key world error value kind actor) = False
childControlNotRoot {name} {key} {world} {error} {value} ne ke trace aligned empty unique kind actor {parent} {component} control birth =
  case readControlSource ne ke trace aligned kind actor control of
    (fiber ** found) => noRoot kind (actionBeforeState control) fiber found (parentFor fiber found)
  where
    0 parentFor : (fiber : Fiber name key value world error) ->
      lookupFiber @{ne} actor (registry (actionBeforeState control)) = Just fiber -> fiberParent fiber = ChildOf parent
    parentFor fiber found = cong fst (uniqueRawBirthMetadata name key world error value ne ke trace unique actor
      (fiberParent fiber) (ChildOf parent) (fiberComponent fiber) component
      (rawMetadataBirthAtPrefix name key world error value ne ke trace (beforeActionOccurrence control)
        (MoreTransitions (locatedTransition control) (afterActionOccurrence control)) (actionOccurrenceDecomposition control)
        (alignedBeforePhysicalHit control aligned) empty actor fiber found)
      (generatedRegistrationActionOccurrence birth))

    0 noRoot : (remove : Bool) -> (cut : SystemState name key value world error) -> (fiber : Fiber name key value world error) ->
      lookupFiber @{ne} actor (registry cut) = Just fiber -> fiberParent fiber = ChildOf parent ->
      rootCommand ne cut (generatedOrchestrationAction name key world error value remove actor) = False
    noRoot False cut fiber found child = rewrite found in rewrite child in Refl
    noRoot True cut fiber found child = rewrite found in rewrite child in Refl

||| Physical generated-control classification also witnesses the immutable
||| native child birth, even when that generation is gone at the endpoint.
export
0 childBirthFromNonRootControl : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {first, end : SystemState name key value world error} ->
  (trace : Transitions first end) -> AlignedTransitions name key world error value ne ke trace -> bindings (registry first) = [] ->
  (kind : Bool) -> (actor : name) ->
  (control : LocatedActionOccurrence (generatedOrchestrationAction name key world error value kind actor) trace) ->
  rootCommand ne (actionBeforeState control) (generatedOrchestrationAction name key world error value kind actor) = False ->
  (parent : name ** component : Component key value world error ** LocatedGeneratedRegistration actor parent component trace)
childBirthFromNonRootControl {name} {key} {world} {error} {value} ne ke trace aligned empty kind actor control internal =
  case readControlSource ne ke trace aligned kind actor control of
    (fiber ** found) => readParent fiber found (fiberParent fiber) Refl
  where
    0 rootWouldMatch : (remove : Bool) -> (fiber : Fiber name key value world error) ->
      lookupFiber @{ne} actor (registry (actionBeforeState control)) = Just fiber -> fiberParent fiber = Root ->
      rootCommand ne (actionBeforeState control) (generatedOrchestrationAction name key world error value remove actor) = True
    rootWouldMatch False fiber found root = rewrite found in rewrite root in Refl
    rootWouldMatch True fiber found root = rewrite found in rewrite root in Refl

    0 asBirth : {parent : name} -> {component : Component key value world error} ->
      LocatedActionOccurrence (OInsert actor (ChildOf parent) component) trace -> LocatedGeneratedRegistration actor parent component trace
    asBirth (MkLocatedActionOccurrence before afterState history insert rest label exact) =
      MkLocatedGeneratedRegistration before afterState history insert rest label exact

    0 readParent : (fiber : Fiber name key value world error) -> lookupFiber @{ne} actor (registry (actionBeforeState control)) = Just fiber ->
      (parent : Parent name) -> fiberParent fiber = parent ->
      (p : name ** c : Component key value world error ** LocatedGeneratedRegistration actor p c trace)
    readParent fiber found Root root = void (absurd (trans (sym internal) (rootWouldMatch kind fiber found root)))
    readParent fiber found (ChildOf parent) child = (parent ** fiberComponent fiber ** asBirth
      (replace {p = \p => LocatedActionOccurrence (OInsert actor p (fiberComponent fiber)) trace} child
        (rawMetadataBirthAtPrefix name key world error value ne ke trace (beforeActionOccurrence control)
          (MoreTransitions (locatedTransition control) (afterActionOccurrence control)) (actionOccurrenceDecomposition control)
          (alignedBeforePhysicalHit control aligned) empty actor fiber found)))
