module DGamma.CP5L3R10NativeForwardMaps

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP5L3R7NoKeyEffectsEqual
import DGamma.CP5L3R7NoKeyForwardTotal
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| On the empty-key Unit host, each successful actual forward edge is
||| defined on arbitrary inputs and the two resulting effect states agree.
||| This is only forward effect comparison, not trace independence.
public export
0 l3r10NativeForwardMaps :
  {beforeL, afterL, beforeR, afterR : SystemState Nat Void (const Unit) Unit Void} ->
  (keyEq : DecEq Void) -> (sourceEdge : Transition beforeL afterL) -> (replayedEdge : Transition beforeR afterR) ->
  PartialMapsRelated (EffectStateEquivalence keyEq) (partialEffectMap sourceEdge) (partialEffectMap replayedEdge)
l3r10NativeForwardMaps keyEq sourceEdge replayedEdge {x} {y} _ =
  case l3r7NoKeyForwardTotal sourceEdge x of
    (left ** leftExact) => case l3r7NoKeyForwardTotal replayedEdge y of
      (right ** rightExact) => rewrite leftExact in rewrite rightExact in PartialDefined (l3r7NoKeyEffectsEqual keyEq left right)
