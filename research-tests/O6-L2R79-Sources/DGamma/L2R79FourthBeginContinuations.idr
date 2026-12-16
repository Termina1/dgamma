module DGamma.L2R79FourthBeginContinuations

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R5Extensional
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
import DGamma.L2R77MixedSuffixGrammar
import DGamma.L2R77MixedSuffixRequestsSame
import DGamma.L2R78RetainedFinish
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R79BeginFinishResults
import DGamma.L2R79RetainedFinishChild
import DGamma.L2R79TwoBeginControls
import DGamma.L2R79OneBeginControls
import DGamma.L2R79BeginControlSuffix

%default total
%unbound_implicits off

||| Pair the actual post-Begin Finish, Retire and Remove before lifting
||| the reached suffix result back into the two literal continuations.
export
0 fourthBeginContinuations :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (three : MixedPacketRead actual (FS (FS FZ))) ->
  (two : MixedPacketRead actual (FS FZ)) -> (one : MixedPacketRead actual FZ) ->
  (left : RetainedFinish (mixedCoreRest two)) -> (right : RetainedBeginFinish (mixedCoreRest one)) ->
  (RegistryExtensional Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries)
      (replayedEnd (mixedSuffix two)) (replayedEnd (mixedSuffix one)),
   SameExternalOrchestration (fst fixtureDictionaries)
     (appendTransitions (replayedTape (mixedCoreRest two)) (replayedTape (mixedSuffix two)))
     (MoreTransitions (Fired {before = retainedOpened right} {afterState = retainedFinished right}
       (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag (retainedNextCheck right))
       (appendTransitions (retainedControls right) (replayedTape (mixedSuffix one)))))
fourthBeginContinuations three two one left right = case twoBeginControls two left of
  (_ ** (lr ** (ld ** (lx, lrOp, lrTag, ldOp, _)))) => case oneBeginControls one right of
    (_ ** (rr ** (rd ** (rx, rrOp, rrTag, rdOp, _)))) => case beginControlSuffix lr rr ld rd
      (replayedTape (mixedSuffix two)) (replayedTape (mixedSuffix one)) lrOp lrTag rrOp rrTag ldOp rdOp
      (mixedSuffixGrammar two) (mixedSuffixRequestsSame two one) (retainedFinishChild three two left)
      (beginFinishResults two one left right) of
      (ends, order) => (snapshotIntoExtensional (fst fixtureDictionaries)
          (replayedEnd (mixedSuffix two)) (replayedEnd (mixedSuffix one)) ends,
        replace {p = \tail => SameExternalOrchestration (fst fixtureDictionaries)
          (appendTransitions (replayedTape (mixedCoreRest two)) (replayedTape (mixedSuffix two))) (MoreTransitions rf tail)}
          (cong (\core => appendTransitions core (replayedTape (mixedSuffix one))) (sym rx))
          (replace {p = \core => SameExternalOrchestration (fst fixtureDictionaries)
            (appendTransitions core (replayedTape (mixedSuffix two)))
            (MoreTransitions rf (MoreTransitions rr (MoreTransitions rd (replayedTape (mixedSuffix one)))))}
            (trans (cong (MoreTransitions lf) (sym lx)) (sym (retainedFinishHead left)))
            (SkipLeftInternal lf (MoreTransitions lr (MoreTransitions ld (replayedTape (mixedSuffix two))))
              (lifecycleInternal (fst fixtureDictionaries) lf Refl)
              (SkipRightInternal rf (MoreTransitions rr (MoreTransitions rd (replayedTape (mixedSuffix one))))
                (lifecycleInternal (fst fixtureDictionaries) rf Refl) order))))
  where
    0 lf : Transition (mixedInserted two) (retainedAfter left)
    lf = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag (retainedFinishCheck left)

    0 rf : Transition (retainedOpened right) (retainedFinished right)
    rf = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag (retainedNextCheck right)
