module DGamma.L2R60NativeMapAtOccurrence

import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R60OwnerEffectShape
import DGamma.L2R60NativeMapSpine

%default total
%unbound_implicits off

||| Read the checked native effect map at ANY selected physical edge. The
||| occurrence ties the dictionary, rule and native state to the map.
export
0 nativeMapAtOccurrence : {first, last, before, after : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {trace : Transitions first last} -> {edge : Transition before after} ->
  NativeMapSpine trace -> OccursIn edge trace -> OwnerEffectShape (transitionActor edge) (partialEffectMap edge)
nativeMapAtOccurrence (NativeMapNext head rest) OccursHere = head
nativeMapAtOccurrence (NativeMapNext head rest) (OccursLater later) = nativeMapAtOccurrence rest later
