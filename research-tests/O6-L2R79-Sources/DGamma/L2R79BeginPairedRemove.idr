module DGamma.L2R79BeginPairedRemove

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R72RestoredPassage
import DGamma.L2R76Child5RemoveInternal
import DGamma.L2R76NativeChildRemoveSnapshot

%default total
%unbound_implicits off

||| Compare both real Removes and classify each at its own retired child.
export
0 beginPairedRemove :
  {a, b, c, d : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (left : Transition a b) -> (right : Transition c d) ->
  (0 leftOp : transitionAction left = ORemove 5) -> (0 rightOp : transitionAction right = ORemove 5) ->
  (0 leftFound : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry a) = Just (retireFiber (freshFiber (smallComponent False) (ChildOf 2)))) ->
  (0 rightFound : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry c) = Just (retireFiber (freshFiber (smallComponent False) (ChildOf 2)))) ->
  (0 same : runtimeSnapshot a = runtimeSnapshot c) ->
  (runtimeSnapshot b = runtimeSnapshot d,
   Not (RootOrchestrationStep (fst fixtureDictionaries) left), Not (RootOrchestrationStep (fst fixtureDictionaries) right))
beginPairedRemove left right leftOp rightOp leftFound rightFound same =
  (trans (nativeChildRemoveSnapshot left leftOp)
    (trans (cong erase same) (sym (nativeChildRemoveSnapshot right rightOp))),
   child5RemoveInternal left leftOp leftFound, child5RemoveInternal right rightOp rightFound)
  where
    0 erase : RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    erase (MkRuntimeSnapshot ambient entries) = MkRuntimeSnapshot ambient
      (deleteEntries @{fst fixtureDictionaries} 5 entries)
