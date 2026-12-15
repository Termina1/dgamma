module DGamma.R251ComposeSerialGap

import DGamma.Calculus
import DGamma.CP3
import DGamma.R251SerialGap

%default total
%unbound_implicits off

||| Compose successive native gaps, preserving their actual splice.
public export
0 r251ComposeSerialGap :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, first, second, third : SystemState name key value world error} ->
  (prior : Transitions initial first) -> {middle : Transitions initial second} ->
  {later : Transitions initial third} ->
  R251SerialGap name key world error value prior middle ->
  R251SerialGap name key world error value middle later ->
  R251SerialGap name key world error value prior later
r251ComposeSerialGap prior (R251Gap left leftExact) (R251Gap right rightExact) =
  R251Gap (appendTransitions left right)
    (trans (sym (appendTransitionsAssociative prior left right))
      (trans (cong (\part => appendTransitions part right) leftExact) rightExact))
