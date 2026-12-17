module DGamma.R269ReadLocalHit

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.R269LocalHit
import DGamma.R269LocateSegment
import DGamma.R269LocalizedBefore

%default total
%unbound_implicits off

public export
0 r269ReadLocalHit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, start, end, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (front : Transitions initial start) -> (segment : Transitions start end) -> (outside : Transitions end final) ->
  (0 split : appendTransitions front (appendTransitions segment outside) = tape) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request tape) ->
  LTE (transitionCount front) (locatedActionOrdinal hit) ->
  LT (locatedActionOrdinal hit) (transitionCount front + transitionCount segment) ->
  R269LocalHit front segment hit
r269ReadLocalHit {tape} front segment outside split hit lower upper =
  case r269LocateSegment front segment outside split hit lower upper of
    (local ** at) => MkR269LocalHit local at (r269LocalizedBefore tape front segment outside split hit local at)
