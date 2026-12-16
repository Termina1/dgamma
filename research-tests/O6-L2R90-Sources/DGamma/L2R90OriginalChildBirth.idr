module DGamma.L2R90OriginalChildBirth

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PacketStates
import DGamma.L2R72PhysicalCut

%default total
%unbound_implicits off

||| Locate the actual original Child5 Insert, at the prefix of this cut.
||| The tail consists of the other four original edges and the real late
||| suffix. No occurrence from the restored packet is used.
export
0 originalChildBirth :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (old : OriginalPacketCut root comp birth cut) ->
  Subset (LocatedActionOccurrence (OInsert 5 (ChildOf 2) (smallComponent False)) run)
    (\child => locatedActionOrdinal child = ordinal)
originalChildBirth birth cut old = Element
  (MkLocatedActionOccurrence (cutState cut) (oldBorn old) (cutPrefix cut) child
    (appendTransitions rest suffix) Refl split) (cutCount cut)
  where
    0 child : Transition (cutState cut) (oldBorn old)
    child = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 (ChildOf 2) (smallComponent False)) OInsertTag (insertEdge (originalPacket old))

    0 rest : Transitions (oldBorn old) (actionBeforeState birth)
    rest = MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) LBeginTag
      (beginEdge (originalPacket old)))
      (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag
        (finishEdge (originalPacket old)))
        (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 5) ORetireTag
          (retireEdge (originalPacket old)))
          (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) ORemoveTag
            (removeEdge (originalPacket old))) NoTransitions)))

    0 suffix : Transitions (actionBeforeState birth) last
    suffix = MoreTransitions (locatedTransition birth) (afterActionOccurrence birth)

    0 split : appendTransitions (cutPrefix cut) (MoreTransitions child (appendTransitions rest suffix)) = run
    split = trans (sym (appendTransitionsAssociative (cutPrefix cut) (MoreTransitions child rest) suffix))
      (trans (cong (\front => appendTransitions front suffix)
        (trans (cong (appendTransitions (cutPrefix cut)) (exactCrossing old)) (cutSplit cut)))
        (actionOccurrenceDecomposition birth))
