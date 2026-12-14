module DGamma.L2R60JoinNativeMaps

import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R60OwnerEffectShape
import DGamma.L2R60NativeMapSpine

%default total
%unbound_implicits off

||| Compose edge observations by the same physical append as the native tape.
export
0 appendNativeMaps : {first, via, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {before : Transitions first via} -> {after : Transitions via last} ->
  NativeMapSpine before -> NativeMapSpine after -> NativeMapSpine (appendTransitions before after)
appendNativeMaps NativeMapEnd after = after
appendNativeMaps (NativeMapNext edge tail) after = NativeMapNext edge (appendNativeMaps tail after)
