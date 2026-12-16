module DGamma.L2R78ThirdFinishContinuations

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
import DGamma.L2R5Extensional
import DGamma.L2R76SnapshotSuffixAction
import DGamma.L2R76SyncActualSuffixes
import DGamma.L2R77MixedSuffixGrammar
import DGamma.L2R77MixedSuffixRequestsSame
import DGamma.L2R78FinishPairedRetire
import DGamma.L2R78FinishPairedRemove

%default total
%unbound_implicits off

||| Synchronize only after the actual paired Retire and Remove. The two
||| real suffix tapes keep their own checked endpoints and external order.
export
0 thirdFinishContinuations :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  {three : MixedPacketRead actual (FS (FS FZ))} -> {two : MixedPacketRead actual (FS FZ)} ->
  (neighbors : FinishNeighbors three two) -> RetainedFinish (mixedCoreRest two) ->
  (RegistryExtensional Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries)
      (replayedEnd (mixedSuffix three)) (replayedEnd (mixedSuffix two)),
   SameExternalOrchestration (fst fixtureDictionaries)
     (MoreTransitions (retireLeft neighbors) (MoreTransitions (removeLeft neighbors) (replayedTape (mixedSuffix three))))
     (MoreTransitions (retireRight neighbors) (MoreTransitions (removeRight neighbors) (replayedTape (mixedSuffix two)))))
thirdFinishContinuations {three} {two} neighbors retained = case finishPairedRetire neighbors retained of
  (_, leftRetireInternal, rightRetireInternal) => case finishPairedRemove neighbors retained of
    (same, leftRemoveInternal, rightRemoveInternal) => case syncActualSuffixes (fst fixtureDictionaries)
      (replayedTape (mixedSuffix three)) (replayedTape (mixedSuffix two))
      (mixedSuffixGrammar three) (mixedSuffixRequestsSame three two) same of
        (endpoints, external) =>
          (snapshotIntoExtensional (fst fixtureDictionaries) (replayedEnd (mixedSuffix three)) (replayedEnd (mixedSuffix two)) endpoints,
           SkipLeftInternal (retireLeft neighbors) (MoreTransitions (removeLeft neighbors) (replayedTape (mixedSuffix three))) leftRetireInternal
             (SkipRightInternal (retireRight neighbors) (MoreTransitions (removeRight neighbors) (replayedTape (mixedSuffix two))) rightRetireInternal
               (SkipLeftInternal (removeLeft neighbors) (replayedTape (mixedSuffix three)) leftRemoveInternal
                 (SkipRightInternal (removeRight neighbors) (replayedTape (mixedSuffix two)) rightRemoveInternal external))))
