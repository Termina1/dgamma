module DGamma.R264EqualWidthSuffix

import DGamma.Calculus
import DGamma.CP3
import DGamma.R264DropTape
import DGamma.R264DropAtJoin

%default total
%unbound_implicits off

||| Two cuts of equal physical width on the same tape have the same
||| dependent suffix. Neither action words nor equality of names suffice.
public export
0 r264EqualWidthSuffix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, leftCut, rightCut, final : SystemState name key value world error} ->
  (left : Transitions first leftCut) -> (leftTail : Transitions leftCut final) ->
  (right : Transitions first rightCut) -> (rightTail : Transitions rightCut final) ->
  appendTransitions left leftTail = appendTransitions right rightTail ->
  transitionCount left = transitionCount right ->
  the (cut : SystemState name key value world error ** Transitions cut final) (leftCut ** leftTail) =
    (rightCut ** rightTail)
r264EqualWidthSuffix left leftTail right rightTail tape width =
  trans (sym (r264DropAtJoin left leftTail))
    (trans (cong (r264DropTape (transitionCount left)) tape)
      (trans (cong (\n => r264DropTape n (appendTransitions right rightTail)) width)
        (r264DropAtJoin right rightTail)))
