module DGamma.CP5L3R10CheckedRetirementAt

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R10CutCheckedWord
import DGamma.CP5L3R10ScanCheckedPrefix
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Validate a proposed stamp at one requested cut of a checked native word.
||| The cut gives the action equation and the exact aligned prefix gives the
||| generation scan. No projected equality between sibling words is used.
public export
0 l3r10CheckedRetirementAt :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} -> {tape : Transitions first end} ->
  (site : Nat) -> (stamp : RegistrationGeneration Nat) -> L3R7CheckedWord nameEq keyEq word tape ->
  Maybe (packet : LocatedGeneratedOrchestration Nat Void Unit Void (const Unit) nameEq tape **
    (locatedActionOrdinal (generatedOccurrence packet) = site,
      generatedRemoval packet = False, generatedCurrent packet = stamp))
l3r10CheckedRetirementAt {nameEq} {keyEq} {first} {end} {tape} site stamp checked =
  case l3r10CutCheckedWord site checked of
    Nothing => Nothing
    Just (cut ** (earlier ** (remainder ** (earlierWord, remainderWord, count, split)))) =>
      inspect earlier earlierWord remainderWord count split
  where
    0 result : Type
    result = Maybe (packet : LocatedGeneratedOrchestration Nat Void Unit Void (const Unit) nameEq tape **
      (locatedActionOrdinal (generatedOccurrence packet) = site,
        generatedRemoval packet = False, generatedCurrent packet = stamp))

    0 currentAt : (actor : Nat) ->
      (located : LocatedActionOccurrence (ORetire actor) tape) ->
      (0 count : locatedActionOrdinal located = site) ->
      (fiber : Fiber Nat Void (const Unit) Unit Void) ->
      (0 found : lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{nameEq} actor (registry (actionBeforeState located)) = Just fiber) ->
      (parent : Parent Nat) -> (0 parentExact : fiberParent fiber = parent) ->
      (scanOrdinal : Nat) -> (live : GenerationEnvironment Nat) ->
      (0 scanned : GenerationTraceScan nameEq Z [] (beforeActionOccurrence located) scanOrdinal live) ->
      (current : Maybe (RegistrationGeneration Nat)) ->
      (0 exact : lookupCurrentGeneration @{nameEq} actor live = current) -> result
    currentAt actor located count fiber found (ChildOf parent) parentExact scanOrdinal live scanned (Just seen) exact =
      case decEq @{the (DecEq (RegistrationGeneration Nat)) %search} seen stamp of
        No _ => Nothing
        Yes same => Just (MkLocatedGeneratedOrchestration actor False located fiber parent found parentExact
          scanOrdinal live scanned seen exact ** (count, Refl, same))
    currentAt actor located count fiber found parent parentExact scanOrdinal live scanned current exact = Nothing

    0 fiberAt : {priorOps : List (Action Nat Void (const Unit) Unit Void)} ->
      (actor : Nat) -> (located : LocatedActionOccurrence (ORetire actor) tape) ->
      L3R7CheckedWord nameEq keyEq priorOps (beforeActionOccurrence located) ->
      (0 count : locatedActionOrdinal located = site) ->
      (observed : Maybe (Fiber Nat Void (const Unit) Unit Void)) ->
      (0 found : lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{nameEq} actor (registry (actionBeforeState located)) = observed) -> result
    fiberAt actor located prior count Nothing found = Nothing
    fiberAt actor located prior count (Just fiber) found =
      case l3r10ScanCheckedPrefix Z [] prior of
        (scanOrdinal ** (live ** scanned)) => currentAt actor located count fiber found (fiberParent fiber) Refl
          scanOrdinal live scanned (lookupCurrentGeneration @{nameEq} actor live) Refl

    0 inspect : {cut : SystemState Nat Void (const Unit) Unit Void} ->
      {earlierOps, laterOps : List (Action Nat Void (const Unit) Unit Void)} ->
      {remainder : Transitions cut end} -> (earlier : Transitions first cut) ->
      L3R7CheckedWord nameEq keyEq earlierOps earlier -> L3R7CheckedWord nameEq keyEq laterOps remainder ->
      (0 count : transitionCount earlier = site) ->
      (0 split : appendTransitions earlier remainder = tape) -> result
    inspect {cut} earlier earlierWord
      (L3R7CheckedNext {middle = target} (ORetire actor) tag equation tailOps tail checkedTail) count split =
        fiberAt actor (MkLocatedActionOccurrence cut target earlier
          (Fired nameEq keyEq (ORetire actor) tag equation) tail Refl split) earlierWord count
          (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
            @{nameEq} actor (registry cut)) Refl
    inspect earlier earlierWord remainderWord count split = Nothing
