module DGamma.L2R80YieldContinuations

import Data.DPair
import Data.Fin
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R70LifecycleInternal
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R76NativePacketRemove
import DGamma.L2R76FrameSuffixGrammar
import DGamma.L2R76SnapshotSuffixAction
import DGamma.L2R76SuffixFrameRequests
import DGamma.L2R77NativePacketRetire
import DGamma.L2R78NativePacketFinish
import DGamma.L2R79NativePacketBegin
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R79OneBeginControls
import DGamma.L2R80YieldRootDistinct
import DGamma.L2R80YieldFinishedRows
import DGamma.L2R80RestoredYieldTail
import DGamma.L2R80YieldControlSuffix

%default total
%unbound_implicits off

||| Follow the actual retained k=1 Begin/Finish and the literal R72 packet.
||| Check both native control pairs before the two suffixes are compared.
export
0 yieldContinuations :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  (recorded : RetainedBeginFinish (mixedCoreRest one)) ->
  (runtimeSnapshot (replayedEnd (mixedSuffix one)) = runtimeSnapshot newEnd,
   SameExternalOrchestration (fst fixtureDictionaries)
     (appendTransitions (replayedTape (mixedCoreRest one)) (replayedTape (mixedSuffix one))) (restoredYieldTail actual))
yieldContinuations {actual} one recorded = case oneBeginControls one recorded of
  (_ ** (lr ** (ld ** (exact, lrOp, lrTag, ldOp, _)))) => case yieldFinishedRows one recorded of
    (base ** (leftRows, rightRows)) => case yieldControlSuffix lr
      (packetRetire (newFamily actual) (passageNewPacket (reachedPassage actual))) ld
      (packetRemove (newFamily actual) (passageNewPacket (reachedPassage actual)))
      (replayedTape (mixedSuffix one)) (passageNewSuffix (reachedPassage actual))
      lrOp lrTag Refl Refl ldOp Refl (passageRoot (reachedPassage actual)) (yieldRootDistinct one)
      (passageComponent (reachedPassage actual)) base leftRows rightRows
      (retireSource (passageNewPacket (reachedPassage actual))) allowed (replayedRequests (mixedSuffix one)) of
      (ends, order) => (ends, replace
        {p = \core => SameExternalOrchestration (fst fixtureDictionaries)
          (appendTransitions core (replayedTape (mixedSuffix one))) (restoredYieldTail actual)}
        (sym (trans (retainedBeginHead recorded) (cong (\controls => MoreTransitions lb (MoreTransitions lf controls)) exact)))
        (skip lb (packetBegin (newFamily actual) (passageNewPacket (reachedPassage actual))) Refl Refl
          (skip lf (packetFinish (newFamily actual) (passageNewPacket (reachedPassage actual))) Refl Refl order)))
  where
    0 allowed : All (\sig => SnapshotSuffixAction (fst sig)) (nativeRequests (replayedTape (mixedSuffix one)))
    allowed = replace {p = All (\sig => SnapshotSuffixAction (fst sig))}
      (trans (suffixFrameRequests (suffixNativeFrames (restoredSquare actual))) (sym (replayedRequests (mixedSuffix one))))
      (frameSuffixGrammar (suffixNativeFrames (restoredSquare actual)))

    0 lb : Transition (mixedInserted one) (retainedOpened recorded)
    lb = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) LBeginTag (retainedBeginCheck recorded)

    0 lf : Transition (retainedOpened recorded) (retainedFinished recorded)
    lf = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag (retainedNextCheck recorded)

    0 skip : {a, b, c, d, e, f : SystemState Nat Bool (\_ => Unit) Unit String} ->
      {lt : Transitions b e} -> {rt : Transitions d f} -> (left : Transition a b) -> (right : Transition c d) ->
      (0 li : isLifecycleAction (transitionAction left) = True) -> (0 ri : isLifecycleAction (transitionAction right) = True) ->
      SameExternalOrchestration (fst fixtureDictionaries) lt rt ->
      SameExternalOrchestration (fst fixtureDictionaries) (MoreTransitions left lt) (MoreTransitions right rt)
    skip {lt} {rt} left right li ri order = SkipLeftInternal left lt (lifecycleInternal (fst fixtureDictionaries) left li)
      (SkipRightInternal right rt (lifecycleInternal (fst fixtureDictionaries) right ri) order)
