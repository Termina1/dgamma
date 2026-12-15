module DGamma.CP5L3R36RetireOccurrenceForcesTrue

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R17LiveTail
import DGamma.CP5L3R36RetiredThroughLiveTail
import DGamma.CP5RetirementHistorySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| An actual ORetire on a continuously resident suffix forces the terminal
||| bit. This is not a claim about a raw key removed and reused later.
public export
0 l3r36RetireOccurrenceForcesTrue :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, end : SystemState name key value world error} -> {tape : Transitions first end} ->
  (actor : name) -> AlignedTransitions name key world error value nameEq keyEq tape ->
  L3R17LiveTail nameEq actor tape -> ActionOccurs (ORetire actor) tape ->
  (finalCell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry end) = Just finalCell -> retired finalCell = True
l3r36RetireOccurrenceForcesTrue {nameEq} {keyEq} {first} actor
  (AlignedStep {middle} action tag checked _ alignedTail)
  (L3R17LiveStep _ _ _ _ presentLater) (ActionOccursHere _ _ exact) finalCell atEnd =
    case rawRetireTarget name key world error value nameEq keyEq actor first middle tag
      (replace {p = \op => applyAction @{nameEq} @{keyEq} op first = Just (tag, middle)} exact
        (checkedActionProjects nameEq keyEq action first middle tag checked)) of
      (retiredCell ** (found, applied)) =>
        l3r36RetiredThroughLiveTail actor alignedTail presentLater retiredCell finalCell found atEnd applied
l3r36RetireOccurrenceForcesTrue actor (AlignedStep _ _ _ _ alignedTail)
  (L3R17LiveStep _ _ _ _ presentLater) (ActionOccursLater _ _ occurrence) finalCell atEnd =
    l3r36RetireOccurrenceForcesTrue actor alignedTail presentLater occurrence finalCell atEnd
