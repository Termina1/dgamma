module DGamma.CP5L3R10NativeRetirementAt

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5GeneratedRetirementTransportSpike
import DGamma.CP5L3R10NativeActionCut
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect just the one requested cut. The existing native birth scan is run
||| on its actual prefix; a missing fiber, root, or absent generation is not
||| packaged. This function certifies retirements locally, not A9 acceptance.
public export
0 l3r10NativeRetirementAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (site : Nat) -> (tape : Transitions initial finalState) ->
  Maybe (packet : LocatedGeneratedOrchestration name key world error value nameEq tape **
    (locatedActionOrdinal (generatedOccurrence packet) = site, generatedRemoval packet = False))
l3r10NativeRetirementAt {name} {key} {world} {error} {value} nameEq site tape =
  case l3r10NativeActionCut site tape of
    Nothing => Nothing
    Just (ORetire actor ** (located ** ordinal)) =>
      inspectFiber actor located ordinal
        (lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry (actionBeforeState located))) Refl
    Just _ => Nothing
  where
    0 result : Type
    result = Maybe (packet : LocatedGeneratedOrchestration name key world error value nameEq tape **
      (locatedActionOrdinal (generatedOccurrence packet) = site, generatedRemoval packet = False))

    0 inspectCurrent : (actor : name) -> (located : LocatedActionOccurrence (ORetire actor) tape) ->
      (0 atSite : locatedActionOrdinal located = site) -> (fiber : Fiber name key value world error) ->
      (0 found : lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry (actionBeforeState located)) = Just fiber) ->
      (parent : name) -> (0 parentExact : fiberParent fiber = ChildOf parent) ->
      (scanOrdinal : Nat) -> (live : GenerationEnvironment name) ->
      (0 scan : GenerationTraceScan nameEq Z [] (beforeActionOccurrence located) scanOrdinal live) ->
      (observed : Maybe (RegistrationGeneration name)) ->
      (0 exact : lookupCurrentGeneration @{nameEq} actor live = observed) -> result
    inspectCurrent actor located atSite fiber found parent parentExact scanOrdinal live scan Nothing exact = Nothing
    inspectCurrent actor located atSite fiber found parent parentExact scanOrdinal live scan (Just stamp) exact =
      Just (MkLocatedGeneratedOrchestration actor False located fiber parent found parentExact scanOrdinal live scan stamp exact ** (atSite, Refl))

    0 inspectParent : (actor : name) -> (located : LocatedActionOccurrence (ORetire actor) tape) ->
      (0 atSite : locatedActionOrdinal located = site) -> (fiber : Fiber name key value world error) ->
      (0 found : lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry (actionBeforeState located)) = Just fiber) ->
      (observed : Parent name) -> (0 exact : fiberParent fiber = observed) -> result
    inspectParent actor located atSite fiber found Root exact = Nothing
    inspectParent actor located atSite fiber found (ChildOf parent) exact =
      case generatedCompletePrefixScan name key world error value nameEq Z [] (beforeActionOccurrence located) of
        (scanOrdinal ** (live ** scan)) =>
          inspectCurrent actor located atSite fiber found parent exact scanOrdinal live scan
            (lookupCurrentGeneration @{nameEq} actor live) Refl

    0 inspectFiber : (actor : name) -> (located : LocatedActionOccurrence (ORetire actor) tape) ->
      (0 atSite : locatedActionOrdinal located = site) -> (observed : Maybe (Fiber name key value world error)) ->
      (0 exact : lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry (actionBeforeState located)) = observed) -> result
    inspectFiber actor located atSite Nothing exact = Nothing
    inspectFiber actor located atSite (Just fiber) exact = inspectParent actor located atSite fiber exact (fiberParent fiber) Refl
