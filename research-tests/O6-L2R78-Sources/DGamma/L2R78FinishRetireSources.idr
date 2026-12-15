module DGamma.L2R78FinishRetireSources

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
import DGamma.L2R71InactiveInsertFrame
import DGamma.L2R77ThreeCutChildFresh
import DGamma.L2R78FinishLocalSquare

%default total
%unbound_implicits off

||| Child5 is present at the original after-Finish boundary. The actual
||| late Root is distinct by freshness; its native insertion preserves
||| that row. The reached local square transports the observation to the
||| other actual Retire source, before either Retire is folded.
export
0 finishRetireSources :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  {three : MixedPacketRead actual (FS (FS FZ))} -> {two : MixedPacketRead actual (FS FZ)} ->
  (neighbors : FinishNeighbors three two) -> RetainedFinish (mixedCoreRest two) ->
  (lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry (mixedInserted three)) = Just (freshFiber (smallComponent False) (ChildOf 2)),
   lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry (rightFinished neighbors)) = Just (freshFiber (smallComponent False) (ChildOf 2)))
finishRetireSources {actual} {three} neighbors retained =
  (left, trans (sym (extensionalLookup (snapshotIntoExtensional (fst fixtureDictionaries) (mixedInserted three)
    (rightFinished neighbors) (finishLocalSquare neighbors retained)) 5)) left)
  where
    0 before : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      5 (registry (segmentState (mixedCut three))) = Just (freshFiber (smallComponent False) (ChildOf 2))
    before = threeCutChildFresh actual (mixedCut three)

    0 foreign : Not (the Nat 5 = passageRoot (reachedPassage actual))
    foreign same = case trans (sym before) (replace
      {p = \name => lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
        {value = \_ => Unit} name (registry (segmentState (mixedCut three))) = Nothing}
      (sym same) (mixedAbsent three)) of Refl impossible

    0 left : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      5 (registry (mixedInserted three)) = Just (freshFiber (smallComponent False) (ChildOf 2))
    left = trans (fst (snd (inactiveInsertFrame (fst fixtureDictionaries) (snd fixtureDictionaries)
      5 (passageRoot (reachedPassage actual)) foreign Root (passageComponent (reachedPassage actual))
      (segmentState (mixedCut three)) (mixedInserted three) (freshFiber (smallComponent False) (ChildOf 2)) (mixedRootCheck three)))) before
