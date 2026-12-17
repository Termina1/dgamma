module DGamma.L2R82PassageTailCatalog

import Data.List
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Iteration
import DGamma.L2R18NativePassage
import DGamma.L2R82WordCatalog
import DGamma.L2R82NativeCatalogWord

%default total
%unbound_implicits off

||| The passage's own continuation-word equality preserves every catalog
||| row at a shared physical offset, not just the word of root names.
export
0 passageTailCatalog : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (passage : NativeRootPassage name key world error value old new) -> (offset : Nat) ->
  scanRootCatalog offset (passageOldTailTrail passage) = scanRootCatalog offset (passageNewTailTrail passage)
passageTailCatalog passage offset = trans (nativeCatalogWord (passageOldTailTrail passage) offset)
  (trans (cong (wordCatalog offset) (passageTailWord passage)) (sym (nativeCatalogWord (passageNewTailTrail passage) offset)))
