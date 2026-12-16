module DGamma.L2R108RunEarlyRoot

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R86RunGuardedRoot
import DGamma.L2R108PacketCutGuards
import DGamma.L2R108EarlyRoot

%default total
%unbound_implicits off

||| One genuine early Root trial on the exact original cut state.
export
runEarlyRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 owner, child : name} -> (root : name) -> (moving : Component key value world error) ->
  {0 a, z : SystemState name key value world error} -> {0 core : Transitions a z} -> {0 ordinal : Nat} ->
  (cut : PhysicalCut core ordinal) -> {0 prior : DGamma.CP3.AvailabilityTrace name key world error value core} ->
  (0 guards : PacketCutGuards ne ke owner child root moving cut prior) -> EarlyRoot ne ke root moving (cutState cut)
runEarlyRoot ne ke root moving cut guards = case runGuardedRoot ne ke root moving (cutState cut)
    (earlyAbsent guards) (earlyProvision guards) (earlyValid guards) of
  Element reached actual => ReachedEarlyRoot reached actual
