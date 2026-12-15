module DGamma.L2R79OneBeginControls

import Data.DPair
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R77ReadNativeRequestHead
import DGamma.L2R79OneCutRequests
import DGamma.L2R79ReadBeginControls

%default total
%unbound_implicits off

||| Read the checked controls following the retained Finish on literal k=1.
export
0 oneBeginControls :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  (recorded : RetainedBeginFinish (mixedCoreRest one)) ->
  (retired : SystemState Nat Bool (\_ => Unit) Unit String **
    (retire : Transition (retainedFinished recorded) retired ** (remove : Transition retired (replayedEnd (mixedCoreRest one)) **
      (retainedControls recorded = MoreTransitions retire (MoreTransitions remove NoTransitions),
       transitionAction retire = ORetire 5, transitionTag retire = ORetireTag,
       transitionAction remove = ORemove 5, transitionTag remove = ORemoveTag))))
oneBeginControls {actual} one recorded = case readNativeRequestHead
  (Fired {before = mixedInserted one} {afterState = retainedOpened recorded} (fst fixtureDictionaries) (snd fixtureDictionaries)
    (LBegin 2) LBeginTag (retainedBeginCheck recorded)) (MoreTransitions finish (retainedControls recorded))
  (LBegin 2) LBeginTag [(LAdvance 2, LFinishTag), (ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)]
  (trans (sym (cong nativeRequests (retainedBeginHead recorded)))
    (trans (replayedRequests (mixedCoreRest one)) (oneCutRequests actual (mixedCut one)))) of
    (_, _, afterBegin) => case readNativeRequestHead finish (retainedControls recorded) (LAdvance 2) LFinishTag
      [(ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)] afterBegin of
      (_, _, controls) => readBeginControls (retainedControls recorded) controls
  where
    0 finish : Transition (retainedOpened recorded) (retainedFinished recorded)
    finish = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag (retainedNextCheck recorded)
