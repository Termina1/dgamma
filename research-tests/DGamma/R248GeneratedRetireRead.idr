module DGamma.R248GeneratedRetireRead

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5RetirementHistorySpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the actual retirement at the packet's physical coordinate. Kind
||| and actor are observed equalities, not a way to rewrite the tape itself.
public export
0 r248GeneratedRetireRead :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, end : SystemState name key value world error} -> (tape : Transitions initial end) ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq tape) ->
  generatedRemoval packet = False -> (actor : name) -> generatedActor packet = actor ->
  rawClosingActionAt name key world error value (locatedActionOrdinal (generatedOccurrence packet)) tape = Just (ORetire actor)
r248GeneratedRetireRead {name} {key} {world} {error} {value} tape packet kind actor actorExact =
  trans (rawClosingActionAtLocated name key world error value tape
    (generatedOrchestrationAction name key world error value (generatedRemoval packet) (generatedActor packet))
    (generatedOccurrence packet))
    (cong Just (trans (cong (\removed => generatedOrchestrationAction name key world error value removed (generatedActor packet)) kind)
      (cong ORetire actorExact)))
