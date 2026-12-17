module DGamma.R242RequestCell

import DGamma.Calculus
import DGamma.R222SerialCheckedReplay

%default total
%unbound_implicits off

||| Compute the interpreter request of an actual physical edge without
||| pattern-matching on any guessed action, rule tag, state or dictionary.
public export
0 r242NativeConsRequest :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, next, final : SystemState name key value world error} ->
  (edge : Transition first next) -> (tail : Transitions next final) ->
  macroNativeWord (MoreTransitions edge tail) = transitionAction edge :: macroNativeWord tail
r242NativeConsRequest (Fired _ _ _ _ _) tail = Refl
