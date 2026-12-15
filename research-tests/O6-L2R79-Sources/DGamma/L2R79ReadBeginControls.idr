module DGamma.L2R79ReadBeginControls

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R75NativeRequests
import DGamma.L2R76NativeRequestCount
import DGamma.L2R77NativeWidthTwo
import DGamma.L2R77ReadNativeRequestHead

%default total
%unbound_implicits off

||| Take apart this physical two-edge tape, then read the separate labels
||| and tags of its actual Retire and Remove. No reconstructed transition.
export
0 readBeginControls : {a, b : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (tape : Transitions a b) ->
  (0 sig : nativeRequests tape = [(ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)]) ->
  (retired : SystemState Nat Bool (\_ => Unit) Unit String **
    (retire : Transition a retired ** (remove : Transition retired b **
      (tape = MoreTransitions retire (MoreTransitions remove NoTransitions),
       transitionAction retire = ORetire 5, transitionTag retire = ORetireTag,
       transitionAction remove = ORemove 5, transitionTag remove = ORemoveTag))))
readBeginControls tape sig = case nativeWidthTwo tape (trans (sym (nativeRequestCount tape)) (cong length sig)) of
  (retired ** (retire ** (remove ** exact))) =>
    case readNativeRequestHead retire (MoreTransitions remove NoTransitions) (ORetire 5) ORetireTag [(ORemove 5, ORemoveTag)]
      (trans (sym (cong nativeRequests exact)) sig) of
      (ret, retTag, afterRetire) => case readNativeRequestHead remove NoTransitions (ORemove 5) ORemoveTag [] afterRetire of
        (rem, remTag, _) => (retired ** (retire ** (remove ** (exact, ret, retTag, rem, remTag))))
