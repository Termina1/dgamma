module DGamma.L2R95NativePacketChildOccurrence

import Data.DPair
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R18ReleaseInterval
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketActionForm
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanSpine

%default total
%unbound_implicits off

||| Locate the actual first slot on the same global tape as the late Root.
||| Its genuine cut coordinate precedes the late one: the suffix is nonempty.
export
0 nativePacketChildOccurrence : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 tape : Transitions a z} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) tape) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) ->
  (0 spine : SlotScanSpine (fst (packetEdgeDictionaries (locatedTransition birth)))
    (snd (packetEdgeDictionaries (locatedTransition birth))) comp (Just ChildBirth) (cutTrail cut) BirthInput) ->
  (child : Component Bool (\_ => Unit) Unit String **
    (site : LocatedActionOccurrence (OInsert 5 (ChildOf 2) child) tape **
      (locatedActionOrdinal site = ordinal, LT (locatedActionOrdinal site) (locatedActionOrdinal birth))))
nativePacketChildOccurrence {a} {z} {tape} {root} {comp} birth {ordinal} cut spine = readSpine spine (cutSplit cut)
  where
    0 strictlyMore : (n, k : Nat) -> LT n (n + S k)
    strictlyMore Z k = LTESucc LTEZero
    strictlyMore (S n) k = LTESucc (strictlyMore n k)

    0 childLabel : {0 op : Action Nat Bool (\_ => Unit) Unit String} -> (0 form : PacketActionForm ChildBirth op) ->
      (child : Component Bool (\_ => Unit) Unit String ** op = OInsert 5 (ChildOf 2) child)
    childLabel (ChildForm {comp = child}) = (child ** Refl)

    0 readSpine : {0 suffix : Transitions (cutState cut) (actionBeforeState birth)} ->
      {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) suffix} ->
      (0 read : SlotScanSpine (fst (packetEdgeDictionaries (locatedTransition birth)))
        (snd (packetEdgeDictionaries (locatedTransition birth))) comp (Just ChildBirth) trail BirthInput) ->
      (0 joined : appendTransitions (cutPrefix cut) suffix = beforeActionOccurrence birth) ->
      (child : Component Bool (\_ => Unit) Unit String **
        (site : LocatedActionOccurrence (OInsert 5 (ChildOf 2) child) tape **
          (locatedActionOrdinal site = ordinal, LT (locatedActionOrdinal site) (locatedActionOrdinal birth))))
    readSpine (SlotScanStep {b = born} {rest} edge seen _ _) joined =
      case seen of
        SeenPacketEdge form _ _ => case childLabel form of
          (child ** label) => (child ** (MkLocatedActionOccurrence (cutState cut) born (cutPrefix cut) edge
            (appendTransitions rest (MoreTransitions (locatedTransition birth) (afterActionOccurrence birth))) label
            (trans (sym (appendTransitionsAssociative (cutPrefix cut) (MoreTransitions edge rest)
              (MoreTransitions (locatedTransition birth) (afterActionOccurrence birth))))
              (trans (cong (\head => appendTransitions head (MoreTransitions (locatedTransition birth)
                (afterActionOccurrence birth))) joined) (actionOccurrenceDecomposition birth))) **
              (cutCount cut, replace {p = \n => LT (transitionCount (cutPrefix cut)) n}
                (trans (sym (releaseAppendCount (cutPrefix cut) (MoreTransitions edge rest))) (cong transitionCount joined))
                (strictlyMore (transitionCount (cutPrefix cut)) (transitionCount rest)))))
