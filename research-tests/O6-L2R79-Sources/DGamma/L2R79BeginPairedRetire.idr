module DGamma.L2R79BeginPairedRetire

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
import DGamma.L2R77Child5RetireInternal
import DGamma.L2R77NativeChildRetireSnapshot

%default total
%unbound_implicits off

||| Compare the actual paired Retires at Child5 and prove each internal
||| using the lookup on its own source. The raw replacement is pointwise.
export
0 beginPairedRetire :
  {a, b, c, d : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (left : Transition a b) -> (right : Transition c d) ->
  (0 leftOp : transitionAction left = ORetire 5) -> (0 rightOp : transitionAction right = ORetire 5) ->
  (0 leftFound : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry a) = Just (freshFiber (smallComponent False) (ChildOf 2))) ->
  (0 rightFound : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry c) = Just (freshFiber (smallComponent False) (ChildOf 2))) ->
  (0 same : runtimeSnapshot a = runtimeSnapshot c) ->
  (runtimeSnapshot b = runtimeSnapshot d,
   Not (RootOrchestrationStep (fst fixtureDictionaries) left), Not (RootOrchestrationStep (fst fixtureDictionaries) right))
beginPairedRetire left right leftOp rightOp leftFound rightFound same =
  (trans (nativeChildRetireSnapshot left leftOp leftFound)
    (trans (cong retire same) (sym (nativeChildRetireSnapshot right rightOp rightFound))),
   child5RetireInternal left leftOp leftFound, child5RetireInternal right rightOp rightFound)
  where
    0 retire : RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    retire (MkRuntimeSnapshot ambient entries) = MkRuntimeSnapshot ambient
      (replaceEntries @{fst fixtureDictionaries} 5 (retireFiber (freshFiber (smallComponent False) (ChildOf 2))) entries)
