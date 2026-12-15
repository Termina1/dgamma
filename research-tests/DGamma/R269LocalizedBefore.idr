module DGamma.R269LocalizedBefore

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.R266EmbedOccurrence
import DGamma.R266SameOccurrenceCut

%default total
%unbound_implicits off

||| Re-embed the local position to identify the identical pre-state of
||| the returned occurrence. Equal raw Remove names are not enough.
public export
0 r269LocalizedBefore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, start, end, final : SystemState name key value world error} -> (tape : Transitions initial final) ->
  (front : Transitions initial start) -> (segment : Transitions start end) -> (outside : Transitions end final) ->
  (0 split : appendTransitions front (appendTransitions segment outside) = tape) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request tape) ->
  (local : LocatedActionOccurrence request segment) -> locatedActionOrdinal hit = transitionCount front + locatedActionOrdinal local ->
  actionBeforeState hit = actionBeforeState local
r269LocalizedBefore tape front segment outside split hit local at = case r266EmbedOccurrence tape front segment outside split local of
  (embedded ** (cut, absolute, _)) => trans (r266SameOccurrenceCut hit embedded (trans at (sym absolute))) cut
