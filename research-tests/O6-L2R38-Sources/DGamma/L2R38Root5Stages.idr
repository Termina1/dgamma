module DGamma.L2R38Root5Stages

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5O19ResolvedOpeningRowSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R35EmptyLeafRules
import DGamma.L2R35LeafSuffix
import DGamma.L2R38Root4Frame
import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Only use the keyed Root5 in this observed post-Root4 registry. The
||| opening produces its own next registry, with the original monitor.
export
0 beginRoot5AtFrame : {0 prior : SystemState Nat Bool (\key => Unit) Unit String} ->
  (start : SystemState Nat Bool (\key => Unit) Unit String) ->
  (0 frame : Root4Frame prior start) ->
  CheckedEarlyApplication Nat Bool Unit String (\key => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) start (LBegin 5) LBeginTag
beginRoot5AtFrame start frame =
  o19BeginAtResolvedState (fst fixtureDictionaries) (snd fixtureDictionaries) 5 start
    (anchorComponent False) Root (fiberTable (freshFiber {name = Nat} (anchorComponent False) Root))
    EmptyView (snd (root5AcrossRoot4 frame)) Refl (root4Monitor frame)

||| Check a separate Finish at the *returned* opening state. There is
||| no asserted successor equality or target registry in the inputs.
export
0 finishRoot5AtOpening : {0 prior : SystemState Nat Bool (\key => Unit) Unit String} ->
  (start : SystemState Nat Bool (\key => Unit) Unit String) -> (0 frame : Root4Frame prior start) ->
  (opening : CheckedEarlyApplication Nat Bool Unit String (\key => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) start (LBegin 5) LBeginTag) ->
  CheckedEarlyApplication Nat Bool Unit String (\key => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) (earlyApplicationFinal opening) (LAdvance 5) LFinishTag
finishRoot5AtOpening start frame opening =
  finishEmptyLeafFromOpening (fst fixtureDictionaries) (snd fixtureDictionaries) 5 Root
    (componentProvisions (anchorComponent False)) start (snd (root5AcrossRoot4 frame)) opening

||| Commit the two checked applications to the same singleton suffix.
||| Retain the actual opening and closing indices in its constructor.
export
0 startRoot5FromFrame : {0 prior : SystemState Nat Bool (\key => Unit) Unit String} ->
  (start : SystemState Nat Bool (\key => Unit) Unit String) -> (0 frame : Root4Frame prior start) ->
  (end : SystemState Nat Bool (\key => Unit) Unit String **
    EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5] start end)
startRoot5FromFrame start frame = fromOpening (beginRoot5AtFrame start frame)
  where
    0 fromOpening : (opening : CheckedEarlyApplication Nat Bool Unit String (\key => Unit)
      (fst fixtureDictionaries) (snd fixtureDictionaries) start (LBegin 5) LBeginTag) ->
      (end : SystemState Nat Bool (\key => Unit) Unit String **
        EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5] start end)
    fromOpening opening = fromFinish opening (finishRoot5AtOpening start frame opening)
      where
        0 fromFinish : (opening : CheckedEarlyApplication Nat Bool Unit String (\key => Unit)
          (fst fixtureDictionaries) (snd fixtureDictionaries) start (LBegin 5) LBeginTag) ->
          (closing : CheckedEarlyApplication Nat Bool Unit String (\key => Unit)
            (fst fixtureDictionaries) (snd fixtureDictionaries) (earlyApplicationFinal opening) (LAdvance 5) LFinishTag) ->
          (end : SystemState Nat Bool (\key => Unit) Unit String **
            EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5] start end)
        fromFinish opening closing = (earlyApplicationFinal closing **
          LeafLifeThen {before = start} {opened = earlyApplicationFinal opening}
            {finished = earlyApplicationFinal closing} {end = earlyApplicationFinal closing} 5
            (earlyApplicationChecked opening) (earlyApplicationChecked closing) LeafLifeDone)
