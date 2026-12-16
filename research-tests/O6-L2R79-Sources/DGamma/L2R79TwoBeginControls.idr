module DGamma.L2R79TwoBeginControls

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
import DGamma.L2R78RetainedFinish
import DGamma.L2R77ReadNativeRequestHead
import DGamma.L2R78TwoCutRequests
import DGamma.L2R79ReadBeginControls

%default total
%unbound_implicits off

||| Read the checked controls following the retained Finish on literal k=2.
export
0 twoBeginControls :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (two : MixedPacketRead actual (FS FZ)) ->
  (recorded : RetainedFinish (mixedCoreRest two)) ->
  (retired : SystemState Nat Bool (\_ => Unit) Unit String **
    (retire : Transition (retainedAfter recorded) retired ** (remove : Transition retired (replayedEnd (mixedCoreRest two)) **
      (retainedRemainder recorded = MoreTransitions retire (MoreTransitions remove NoTransitions),
       transitionAction retire = ORetire 5, transitionTag retire = ORetireTag,
       transitionAction remove = ORemove 5, transitionTag remove = ORemoveTag))))
twoBeginControls {actual} two recorded = case readNativeRequestHead
  (Fired {before = mixedInserted two} {afterState = retainedAfter recorded} (fst fixtureDictionaries) (snd fixtureDictionaries)
    (LAdvance 2) LFinishTag (retainedFinishCheck recorded)) (retainedRemainder recorded)
  (LAdvance 2) LFinishTag [(ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)]
  (trans (sym (cong nativeRequests (retainedFinishHead recorded)))
    (trans (replayedRequests (mixedCoreRest two)) (twoCutRequests actual (mixedCut two)))) of
    (_, _, controls) => readBeginControls (retainedRemainder recorded) controls
