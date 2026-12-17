module DGamma.R269ReleaseSourceBound

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike

%default total
%unbound_implicits off

||| The selected release precedes the source bundle boundary because it
||| is physically located in the original owner core.
public export
0 r269ReleaseSourceBound : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, start, end : SystemState name key value world error} ->
  (front : Transitions initial start) -> (core : Transitions start end) ->
  {request : Action name key value world error} -> (release : LocatedActionOccurrence request core) ->
  LT (transitionCount front + locatedActionOrdinal release) (transitionCount (appendTransitions front core))
r269ReleaseSourceBound front core release = replace {p = LT (transitionCount front + locatedActionOrdinal release)}
  (sym (o19TransitionCountAppend front core))
  (replace {p = \slot => LTE slot (transitionCount front + transitionCount core)}
    (sym (plusSuccRightSucc (transitionCount front) (locatedActionOrdinal release)))
    (plusLteMonotoneLeft (transitionCount front) (S (locatedActionOrdinal release)) (transitionCount core)
      (o19LocatedOrdinalBound release)))
