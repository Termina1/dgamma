module DGamma.L2R76SyncActualSuffixes

import Data.DPair
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R75NativeRequests
import DGamma.L2R76SnapshotSuffixAction
import DGamma.L2R76NativeRequestCount
import DGamma.L2R76ActualSuffixStep
import DGamma.L2R76PairedExternalAtSnapshot

%default total
%unbound_implicits off

||| Recursion on the actual two continuations, rather than the inherited
||| old/restored pair. Every step transports the snapshot and separately
||| classifies the genuine source; signature alignment alone is not enough.
export
0 syncActualSuffixes : (ne : DecEq Nat) -> {a, b, c, d : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (left : Transitions a b) -> (right : Transitions c d) ->
  (0 allowed : All (\sig => SnapshotSuffixAction (fst sig)) (nativeRequests left)) ->
  (0 requests : nativeRequests left = nativeRequests right) ->
  (0 same : runtimeSnapshot a = runtimeSnapshot c) ->
  (runtimeSnapshot b = runtimeSnapshot d, SameExternalOrchestration ne left right)
syncActualSuffixes ne NoTransitions NoTransitions _ _ same = (same, SameExternalOrchestrationEnd)
syncActualSuffixes ne NoTransitions (MoreTransitions step rest) _ requests same =
  void (absurd (trans (cong length requests) (nativeRequestCount (MoreTransitions step rest))))
syncActualSuffixes ne (MoreTransitions step rest) NoTransitions _ requests same =
  void (absurd (trans (sym (nativeRequestCount (MoreTransitions step rest))) (cong length requests)))
syncActualSuffixes ne (MoreTransitions (Fired nl kl action tl old) lt)
    (MoreTransitions (Fired nr kr label tr new) rt) (one :: allowed) requests same =
  case consInjective requests of
    (hd, tail) => case syncActualSuffixes ne lt rt allowed tail
      (actualSuffixStep (Fired nl kl action tl old) (Fired nr kr label tr new) one (cong fst hd) same) of
      (endpoint, external) => (endpoint, pairedExternalAtSnapshot ne
        (Fired nl kl action tl old) (Fired nr kr label tr new) lt rt (cong fst hd) same external)
