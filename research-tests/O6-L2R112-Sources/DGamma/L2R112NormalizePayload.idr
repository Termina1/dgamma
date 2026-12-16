module DGamma.L2R112NormalizePayload

import Data.DPair
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R112NativeInput
import DGamma.L2R112ChildSite
import DGamma.L2R112ChildTapeSearch
import DGamma.L2R112DiscoverRawChild
import DGamma.L2R112IteratePayload
import DGamma.L2R112PayloadRun
import DGamma.L2R112SlotFreeRun

%default total
%unbound_implicits off

||| A single raw-name scan chooses the start, not a search for a
||| compatible Root. When absent, no R111 request is evaluated at all.
export
normalizePayload : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child : name) ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} -> {initial : SystemState name key value world error} ->
  (source : NativeInput initialName initialKey initial) -> (terminal : NativeInput initialName initialKey initial **
    (successes : Nat ** SlotFreeRun ne ke owner child source terminal successes))
normalizePayload ne ke owner child source = case discoverRawChild ne child (tape source) of
  TapeLacksChild absent => (source ** (0 ** NoRawChild absent))
  TapeHasChild j site => case iteratePayload ne ke owner child (transitionCount (tape source) `minus` (j + 5)) source j site Refl of
    (terminal ** (endChild ** (steps ** Element run within))) =>
      (terminal ** (steps ** FromRawChild j endChild run within))
