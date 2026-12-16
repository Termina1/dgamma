module DGamma.L2R101ObservedChildCut

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R6ForcedScan
import DGamma.L2R101ControlSourceReads

%default total
%unbound_implicits off

||| Native cut observation: negative release check plus the real reads if
||| this very cell is a control. The cut is indexed by the original edge.
public export
0 ObservedChildCut : DecEq Nat -> DecEq Bool -> (seed, child : Component Bool (\_ => Unit) Unit String) ->
  {initial, before, after : SystemState Nat Bool (\_ => Unit) Unit String} ->
  Transitions initial before -> Transition before after -> Type
ObservedChildCut ne ke seed child {before} past edge =
  (ownChildReleaseStep ne ke seed before (transitionAction edge) = False,
    ControlSourceReads ne child before (transitionAction edge))
