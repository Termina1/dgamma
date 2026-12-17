module DGamma.R247ContinuationEnd

import DGamma.Calculus
import DGamma.CP3
import DGamma.R222SerialCheckedReplay
import DGamma.R236NativeTape
import DGamma.R246ReachedContinuation
import DGamma.R246ContinuationWidth

%default total
%unbound_implicits off

||| Measure the half-open native continuation end on its own reached tape,
||| not on a copied suffix or a user-selected count.
public export
0 r247ContinuationEnd :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final, oldStart, oldEnd : SystemState name key value world error} ->
  {reached : Transitions initial final} -> {start : Nat} ->
  (old : Transitions oldStart oldEnd) ->
  (continuation : R246ReachedContinuation name key world error value reached start (macroNativeWord old)) ->
  transitionCount reached = start + transitionCount old
r247ContinuationEnd old continuation =
  trans (cong transitionCount (sym (continuationExact continuation)))
    (trans (r236NativeAppendCount (continuationPrefix continuation) (continuationTape continuation))
      (cong2 (+) (continuationStart continuation) (r246ContinuationWidth old continuation)))
