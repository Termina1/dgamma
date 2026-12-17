module DGamma.R282OriginJoinFromHistory

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R259AppendedOrigin

%default total
%unbound_implicits off

||| Shared original physical origin + the exact history extension implies
||| that the new hit is the old slot's image under this hop. This exposes
||| why mere equality of returned tapes is insufficient for the join.
public export
0 r282OriginJoinFromHistory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  (prior, next : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (hop : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (cursorTrace prior) (cursorTrace next)) ->
  {a, b : Action name key value world error} ->
  (oldHit : LocatedActionOccurrence a (cursorTrace prior)) -> (newHit : LocatedActionOccurrence b (cursorTrace next)) ->
  (0 history : cursorDerivation next = o19AppendFinite (cursorDerivation prior) hop) ->
  (0 sameOrigin : locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) oldHit) =
    locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation next)) newHit)) ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence hop) newHit) = locatedActionOrdinal oldHit
r282OriginJoinFromHistory {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq}
    {source} prior next hop oldHit newHit history sameOrigin =
  o19FiniteOrdinalInjective (cursorDerivation prior)
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence hop) newHit) oldHit
    (sym (trans sameOrigin (trans
      (cong (\script => locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence script) newHit)) history)
      (cong locatedActionOrdinal (r259AppendedOrigin (cursorDerivation prior) hop newHit)))))
