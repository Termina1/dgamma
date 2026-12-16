module DGamma.L2R73NoAnchorNotForced

import Builtin
import Prelude.Types
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R7Classifier
import DGamma.L2R13ForcedAnchor
import DGamma.L2R72RootScanRead
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Refine the absent-anchor branch of the genuine Root query: its exact
||| native classifier cannot be ForcedOnTrace. This is not a negative
||| production ATTACH result and says nothing about a failed whole scan.
export
0 noAnchorNotForced : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  {slot : Nat} -> (query : RootScanRead ne ke trail slot) ->
  (0 absent : scannedAnchor query = Nothing) -> Not (ForcedOnTrace ne ke trail slot)
noAnchorNotForced ne ke trail {slot} query absent forced =
  case forcedAnchorJust ne ke trail slot (classifierObserved (scannedClosure query))
    (classifierEquation (scannedClosure query)) (classifierComplete (scannedClosure query) forced) of
      (anchor ** present) => noJust (trans (sym absent) (trans (sym (scannedAnchorExact query)) present))
  where
    0 noJust : {cut : Nat} -> Nothing = Just cut -> Void
    noJust Refl impossible
