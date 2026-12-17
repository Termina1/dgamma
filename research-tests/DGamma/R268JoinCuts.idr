module DGamma.R268JoinCuts

import DGamma.Calculus
import DGamma.CP3
import DGamma.R236NativeTape
import DGamma.R268NativeCut

%default total
%unbound_implicits off

||| Lift a relative cut of the actual suffix to its absolute coordinate.
||| The new cut retains the literal tape, including the final suffix.
public export
0 r268JoinCuts : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {left, width : Nat} -> (start : R268NativeCut tape left) ->
  R268NativeCut (cutBack start) width -> R268NativeCut tape (left + width)
r268JoinCuts (MkR268NativeCut _ front middle leftWidth outer)
    (MkR268NativeCut stop segment tail innerWidth inner) =
  MkR268NativeCut stop (appendTransitions front segment) tail
    (trans (r236NativeAppendCount front segment) (cong2 (+) leftWidth innerWidth))
    (trans (appendTransitionsAssociative front segment tail)
      (trans (cong (appendTransitions front) inner) outer))
