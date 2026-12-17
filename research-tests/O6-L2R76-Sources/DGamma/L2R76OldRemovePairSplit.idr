module DGamma.L2R76OldRemovePairSplit

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75OldSegmentSplit
import DGamma.L2R76FourCutRemoveStep
import DGamma.L2R76OldRemoveAtCut
import DGamma.L2R76RemovePairPrefix
import DGamma.L2R76RemoveLateRoot

%default total
%unbound_implicits off

||| Pair the original Remove with the R72 late Root at exactly the retained
||| count-four boundary. This equation is for the literal original tape.
export
0 oldRemovePairSplit : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (cut : MixedPacketCut actual (FS (FS (FS FZ)))) ->
  appendTransitions (removePairPrefix actual cut) (MoreTransitions
    (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) ORemoveTag (fourCutRemoveStep actual cut))
    (MoreTransitions (removeLateRoot actual) (oldRemainder (restoredSquare actual)))) = run
oldRemovePairSplit actual cut =
  trans (cong (appendTransitions (removePairPrefix actual cut)) (sym (cong (\tail => appendTransitions tail suffix) (oldRemoveAtCut actual cut))))
    (trans (appendTransitionsAssociative prior (segmentLeft cut) (appendTransitions (segmentRight cut) suffix))
      (trans (cong (appendTransitions prior) (sym (appendTransitionsAssociative (segmentLeft cut) (segmentRight cut) suffix)))
        (trans (cong (\core => appendTransitions prior (appendTransitions core suffix)) (segmentExact cut)) (oldSegmentSplit actual))))
  where
    0 prior : Transitions first (oldFamily actual 0)
    prior = passagePrefix (reachedPassage actual)

    0 suffix : Transitions (oldFamily actual 5) oldEnd
    suffix = MoreTransitions (removeLateRoot actual) (oldRemainder (restoredSquare actual))
