module DGamma.R284MovedLeftOriginal

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R259AppendedOrigin
import DGamma.R275FiniteOriginCongruent
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R284MovedLeftSite

%default total
%unbound_implicits off

||| Read the moved physical hit back to the original source through the
||| returned cursor's stored history. No following request is an input.
public export
0 r284MovedLeftOriginal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {leftRequest, rightRequest : Action name key value world error} ->
  {left : LocatedActionOccurrence leftRequest (cursorTrace prior)} ->
  {right : LocatedActionOccurrence rightRequest (cursorTrace prior)} ->
  (accepted : R284CertifiedOA prior left right rightOwner) ->
  (moved : R284MovedLeftSite accepted) ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence
    (cursorDerivation (nextCursor (DPair.fst accepted)))) (movedLeft moved)) =
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) left)
r284MovedLeftOriginal {prior} {left} (step ** cert) moved =
  case cert of
    (history, _, _, _) => trans
      (cong (\script => locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence script) (movedLeft moved))) history)
      (trans (cong locatedActionOrdinal (r259AppendedOrigin (cursorDerivation prior)
          (nonEmptyToFiniteAdjacentSwapDerivation (nextNodeStep step)) (movedLeft moved)))
        (r275FiniteOriginCongruent (cursorDerivation prior)
          (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (nonEmptyToFiniteAdjacentSwapDerivation (nextNodeStep step))) (movedLeft moved))
          left (movedLeftHopOrigin moved)))
