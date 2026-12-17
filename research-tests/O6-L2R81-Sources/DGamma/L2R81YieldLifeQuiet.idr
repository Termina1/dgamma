module DGamma.L2R81YieldLifeQuiet

import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R2SmallStates
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R32PhysicalCuts
import DGamma.L2R72RestoredPassage
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R81YieldControlQuiet

%default total
%unbound_implicits off

||| Prefix the actual Begin and Finish, and transport on the exact core
||| equation, not an equality of action lists.
export
0 yieldLifeQuiet :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  (recorded : RetainedBeginFinish (mixedCoreRest one)) ->
  (past : Transitions first (mixedInserted one)) -> (seed : Component Bool (\_ => Unit) Unit String) ->
  ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed past
    (appendTransitions (replayedTape (mixedCoreRest one)) (replayedTape (mixedSuffix one)))
yieldLifeQuiet one recorded past seed = replace
  {p = \core => ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed past
    (appendTransitions core (replayedTape (mixedSuffix one)))} (sym (retainedBeginHead recorded))
  (NativeCutStep Refl (NativeCutStep Refl
    (yieldControlQuiet one recorded
      (appendTransitions (appendTransitions past (MoreTransitions begin NoTransitions)) (MoreTransitions finish NoTransitions)) seed)))
  where
    0 begin : Transition (mixedInserted one) (retainedOpened recorded)
    begin = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) LBeginTag (retainedBeginCheck recorded)

    0 finish : Transition (retainedOpened recorded) (retainedFinished recorded)
    finish = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag (retainedNextCheck recorded)
