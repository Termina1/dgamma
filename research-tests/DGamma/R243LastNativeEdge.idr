module DGamma.R243LastNativeEdge

import DGamma.Calculus

%default total
%unbound_implicits off

||| Keep the real last edge of a known nonempty core, including its typed
||| source state. The earlier core is the exact remainder, not a word cut.
public export
0 r243LastNativeEdge :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, next, end : SystemState name key value world error} ->
  (headEdge : Transition first next) -> (tail : Transitions next end) ->
  (before : SystemState name key value world error **
   earlier : Transitions first before ** edge : Transition before end **
   appendTransitions earlier (MoreTransitions edge NoTransitions) = MoreTransitions headEdge tail)
r243LastNativeEdge headEdge NoTransitions = (_ ** NoTransitions ** headEdge ** Refl)
r243LastNativeEdge headEdge (MoreTransitions nextEdge rest) =
  case r243LastNativeEdge nextEdge rest of
    (before ** earlier ** edge ** exact) =>
      (before ** MoreTransitions headEdge earlier ** edge ** cong (MoreTransitions headEdge) exact)
