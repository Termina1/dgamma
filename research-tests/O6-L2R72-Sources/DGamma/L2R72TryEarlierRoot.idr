module DGamma.L2R72TryEarlierRoot

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R71RootCutPrecheck
import DGamma.L2R72AuthenticateEarlierCut
import DGamma.L2R72ScreenedRootTrial

%default total
%unbound_implicits off

||| Executable candidate test at a proposed strict earlier cut of a real
||| located Root. A positive compatibility screen only starts the trial;
||| the trial can separately report occupancy or checked-rule rejection.
export
tryEarlierRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (comp : Component key value world error) ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) ->
  (trail : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)) ->
  (ordinal : Nat) -> (0 strict : LT ordinal (locatedActionOrdinal birth)) ->
  Either (Not (DGamma.CP3.rootCutCompatible name key world error value ne ke comp ordinal trail = True))
    (ScreenedRootTrial ne ke root comp birth trail ordinal)
tryEarlierRoot ne ke root comp birth trail ordinal strict =
  case rootCutPrecheck ne ke root comp birth trail ordinal strict of
    No blocked => Left blocked
    Yes openCut => Right (authenticateEarlierCut ne ke root comp birth trail ordinal strict openCut)
