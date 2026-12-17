module DGamma.L2R101CatalogNativeSplit

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R8NativeWords
import DGamma.L2R20RetireScans
import DGamma.L2R26WordBirth
import DGamma.L2R32PrefixCausality

%default total
%unbound_implicits off

||| Keep the real physical base offset when scanning either side of an
||| indexed native append. This is the R20 catalog projection, not replay.
export
0 catalogNativeSplit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b, z : SystemState name key value world error} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (seed : Component key value world error) -> (offset : Nat) ->
  (past : Transitions a b) -> (tail : Transitions b z) ->
  scanRootCatalog offset (nativeTrailOfChain (appendTransitions past tail)) =
    scanRootCatalog offset (nativeTrailOfChain past) ++ scanRootCatalog (transitionCount past + offset) (nativeTrailOfChain tail)
catalogNativeSplit ne ke seed offset past tail =
  trans (cong (scanRootCatalog offset) (sym (nativeResearchTapeExact
    (appendAvailability (nativeTrailOfChain past) (nativeTrailOfChain tail)))))
    (fst (retireNativeScanAppend ne ke seed offset 0 (nativeTrailOfChain past) (nativeTrailOfChain tail)))
