module DGamma.L2R83CancelFixedNativePrefix

import Builtin
import Data.DPair
import Data.Maybe
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R77UnconsNative

%default total
%unbound_implicits off

||| Cancel a literal shared native prefix. At each step the intermediate
||| index is the same on both sides, so the dependent head view recovers
||| two tails from exactly that index, with no extensionality assumption.
export
0 cancelFixedNativePrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, pivot, final : SystemState name key value world error} ->
  (past : Transitions first pivot) -> (left, right : Transitions pivot final) ->
  (0 same : appendTransitions past left = appendTransitions past right) -> left = right
cancelFixedNativePrefix NoTransitions left right same = same
cancelFixedNativePrefix (MoreTransitions edge rest) left right same =
  cancelFixedNativePrefix rest left right
    (cong snd (mkDPairInjectiveSnd (justInjective (cong unconsNative same))))
