module DGamma.L2R72AuthenticateEarlierCut

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72AttemptRootInsert
import DGamma.L2R72LocatePhysicalCut
import DGamma.L2R72PhysicalCut
import DGamma.L2R72ScreenedRootTrial

%default total
%unbound_implicits off

||| Consume the positive earlier-cut screen, resolve the actual state at
||| that ordinal, then run the independent name and checked-rule tests.
export
authenticateEarlierCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (comp : Component key value world error) ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) ->
  (trail : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)) ->
  (ordinal : Nat) -> (0 strict : LT ordinal (locatedActionOrdinal birth)) ->
  (0 openCut : DGamma.CP3.rootCutCompatible name key world error value ne ke comp ordinal trail = True) ->
  ScreenedRootTrial ne ke root comp birth trail ordinal
authenticateEarlierCut ne ke root comp birth trail ordinal strict openCut =
  case locatePhysicalCut (beforeActionOccurrence birth) trail ordinal of
    Right cut => MkScreenedRootTrial cut strict openCut (attemptRootInsert ne ke root comp (cutState cut))
    Left outside => void (LTImpliesNotGTE strict (lteSuccLeft outside))
