module DGamma.L2R77ReadNativeRequestHead

import Data.List
import Data.Maybe
import DGamma.Calculus
import DGamma.L2R75NativeRequests

%default total
%unbound_implicits off

||| Refine the already exposed native edge, and keep the request equation
||| for its actual continuation. The observed signature does not create it.
export
0 readNativeRequestHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b, last : SystemState name key value world error} ->
  (edge : Transition a b) -> (tail : Transitions b last) ->
  (act : Action name key value world error) -> (tag : RuleTag) ->
  (more : List (Action name key value world error, RuleTag)) ->
  (0 readback : nativeRequests (MoreTransitions edge tail) = (act, tag) :: more) ->
  (transitionAction edge = act, transitionTag edge = tag, nativeRequests tail = more)
readNativeRequestHead (Fired ne ke action rule checked) tail act tag more readback =
  case consInjective readback of
    (hd, rest) => (cong fst hd, cong snd hd, rest)
