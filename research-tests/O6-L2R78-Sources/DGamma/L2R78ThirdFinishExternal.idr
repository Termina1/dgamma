module DGamma.L2R78ThirdFinishExternal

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
import DGamma.L2R78FinishNeighbors
import DGamma.L2R78RetainedFinish
import DGamma.L2R70LifecycleInternal
import DGamma.L2R75MixedPacketTape
import DGamma.L2R76PrefixAdjacentOrder
import DGamma.L2R77MixedRootEdge
import DGamma.L2R78FinishPairPrefix
import DGamma.L2R78ThirdFinishContinuations

%default total
%unbound_implicits off

||| Lift the proved continuation order through the actual two internal
||| Finishes and matched Root, at the exact shared count-two prefix.
export
0 thirdFinishExternal :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  {three : MixedPacketRead actual (FS (FS FZ))} -> {two : MixedPacketRead actual (FS FZ)} ->
  (neighbors : FinishNeighbors three two) -> RetainedFinish (mixedCoreRest two) ->
  SameExternalOrchestration (fst fixtureDictionaries) (mixedPacketTape three) (mixedPacketTape two)
thirdFinishExternal {actual} {three} {two} neighbors retained =
  transportBoth (leftFinishSplit neighbors) (rightFinishSplit neighbors)
    (prefixAdjacentOrder (fst fixtureDictionaries) (finishPairPrefix actual (mixedCut two))
      (finishLeft neighbors) (mixedRootEdge three) (MoreTransitions (retireLeft neighbors)
        (MoreTransitions (removeLeft neighbors) (replayedTape (mixedSuffix three))))
      (mixedRootEdge two) (finishRight neighbors) (MoreTransitions (retireRight neighbors)
        (MoreTransitions (removeRight neighbors) (replayedTape (mixedSuffix two))))
      (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)))
      Refl Refl (RootInsertStep Refl) (RootInsertStep Refl)
      (lifecycleInternal (fst fixtureDictionaries) (finishLeft neighbors) (cong isLifecycleAction (leftFinishLabel neighbors)))
      (lifecycleInternal (fst fixtureDictionaries) (finishRight neighbors) (cong isLifecycleAction (rightFinishLabel neighbors)))
      (snd (thirdFinishContinuations neighbors retained)))
  where
    0 transportBoth : {left : Transitions first (replayedEnd (mixedSuffix three))} -> {right : Transitions first (replayedEnd (mixedSuffix two))} ->
      (0 eqLeft : left = mixedPacketTape three) -> (0 eqRight : right = mixedPacketTape two) ->
      SameExternalOrchestration (fst fixtureDictionaries) left right ->
      SameExternalOrchestration (fst fixtureDictionaries) (mixedPacketTape three) (mixedPacketTape two)
    transportBoth {right} eqLeft eqRight same = replace {p = SameExternalOrchestration (fst fixtureDictionaries) (mixedPacketTape three)} eqRight
      (replace {p = \tape => SameExternalOrchestration (fst fixtureDictionaries) tape right} eqLeft same)
