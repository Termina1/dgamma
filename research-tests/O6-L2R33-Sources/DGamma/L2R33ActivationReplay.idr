module DGamma.L2R33ActivationReplay

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R10OrdinalData
import DGamma.L2R27Native
import DGamma.L2R33ActivationFixture
import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Owner-bound reached states and actual checked rules. Finish is the tag
||| of LAdvance on an empty program, not a second primitive action.
public export
record LeafActivations (0 source : SystemState Nat Bool (\key => Unit) Unit String) where
  constructor MkLeafActivations
  afterBegin4 : SystemState Nat Bool (\key => Unit) Unit String
  afterFinish4 : SystemState Nat Bool (\key => Unit) Unit String
  afterBegin5 : SystemState Nat Bool (\key => Unit) Unit String
  afterFinish5 : SystemState Nat Bool (\key => Unit) Unit String
  0 begin4Checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (LBegin 4) source = Just (LBeginTag, afterBegin4)
  0 finish4Checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (LAdvance 4) afterBegin4 = Just (LFinishTag, afterFinish4)
  0 begin5Checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (LBegin 5) afterFinish4 = Just (LBeginTag, afterBegin5)
  0 finish5Checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (LAdvance 5) afterBegin5 = Just (LFinishTag, afterFinish5)

public export
activationTrace : {0 source : SystemState Nat Bool (\key => Unit) Unit String} ->
  (extension : LeafActivations source) -> Transitions source (afterFinish5 extension)
activationTrace ext =
  MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 4) LBeginTag (begin4Checked ext))
  (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 4) LFinishTag (finish4Checked ext))
  (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 5) LBeginTag (begin5Checked ext))
  (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 5) LFinishTag (finish5Checked ext)) NoTransitions)))

||| Actual successful suffix of the R27 original.
public export
0 originalActivation : LeafActivations (registeredState 12)
originalActivation = case originalCheckedActivation of
  (b4, f4, b5, f5) => MkLeafActivations (activationCut 1) (activationCut 2) (activationCut 3) (activationCut 4) b4 f4 b5 f5

||| Replay owns all four resulting runtime observations. These equalities
||| are of ordered snapshots, not equality of proof-carrying registries.
public export
record LeafActivationReplay (0 source : SystemState Nat Bool (\key => Unit) Unit String) where
  constructor MkLeafActivationReplay
  leafReplay : LeafActivations source
  0 begin4Snapshot : runtimeSnapshot (afterBegin4 leafReplay) = runtimeSnapshot (activationCut 1)
  0 finish4Snapshot : runtimeSnapshot (afterFinish4 leafReplay) = runtimeSnapshot (activationCut 2)
  0 begin5Snapshot : runtimeSnapshot (afterBegin5 leafReplay) = runtimeSnapshot (activationCut 3)
  0 finish5Snapshot : runtimeSnapshot (afterFinish5 leafReplay) = runtimeSnapshot (activationCut 4)

||| Re-run the checked continuation on this actual admitted source; every
||| successor supplies the next well-formedness proof. No supplied final
||| success, final equality, or final activity premise.
export
0 replayLeafActivation : (source : SystemState Nat Bool (\k => Unit) Unit String) ->
  (0 same : runtimeSnapshot (registeredState 12) = runtimeSnapshot source) ->
  (0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} source = True) ->
  LeafActivationReplay source
replayLeafActivation source same valid =
  case originalCheckedActivation of
    (oldB4, oldF4, oldB5, oldF5) =>
      case checkedAcrossSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 4) LBeginTag
        (registeredState 12) (activationCut 1) source oldB4 same valid of
        MkCheckedSnapshotStep opened4 b4 s1 =>
          case checkedAcrossSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 4) LFinishTag
            (activationCut 1) (activationCut 2) opened4 oldF4 (sym s1)
            (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 4) source opened4 LBeginTag b4) of
            MkCheckedSnapshotStep finished4 f4 s2 =>
              case checkedAcrossSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 5) LBeginTag
                (activationCut 2) (activationCut 3) finished4 oldB5 (sym s2)
                (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 4) opened4 finished4 LFinishTag f4) of
                MkCheckedSnapshotStep opened5 b5 s3 =>
                  case checkedAcrossSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 5) LFinishTag
                    (activationCut 3) (activationCut 4) opened5 oldF5 (sym s3)
                    (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 5) finished4 opened5 LBeginTag b5) of
                    MkCheckedSnapshotStep finished5 f5 s4 =>
                      MkLeafActivationReplay (MkLeafActivations opened4 finished4 opened5 finished5 b4 f4 b5 f5) s1 s2 s3 s4

||| Projection-transparent form of the same four original checked edges.
||| No erased equation is matched to compute states; all cuts are explicit.
public export
0 nativeOriginalActivation : LeafActivations (registeredState 12)
nativeOriginalActivation = MkLeafActivations (activationCut 1) (activationCut 2) (activationCut 3) (activationCut 4)
  (fst originalCheckedActivation) (fst (snd originalCheckedActivation))
  (fst (snd (snd originalCheckedActivation))) (snd (snd (snd originalCheckedActivation)))

||| The original for the extended schedule really contains the four new
||| native transitions. Its endpoint is activationCut 4, not R27 cut 12.
public export
0 extendedRegisteredRun : Transitions (registeredState 0) (activationCut 4)
extendedRegisteredRun = appendTransitions registeredRun (activationTrace nativeOriginalActivation)
