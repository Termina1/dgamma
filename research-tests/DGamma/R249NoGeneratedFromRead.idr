module DGamma.R249NoGeneratedFromRead

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5RawClosingRankSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Eliminate the exact A9 domain by rejecting its physical action read.
public export
0 r249NoGeneratedFromRead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (trace : Transitions initial final) ->
  ((ordinal : Nat) -> (actor : name) -> (removal : Bool) ->
    rawClosingActionAt name key world error value ordinal trace =
      Just (generatedOrchestrationAction name key world error value removal actor) -> Void) ->
  LocatedGeneratedOrchestration name key world error value nameEq trace -> Void
r249NoGeneratedFromRead {name} {key} {world} {error} {value} nameEq trace absent packet =
  absent (locatedActionOrdinal (generatedOccurrence packet)) (generatedActor packet) (generatedRemoval packet)
    (rawClosingActionAtLocated name key world error value trace _ (generatedOccurrence packet))
