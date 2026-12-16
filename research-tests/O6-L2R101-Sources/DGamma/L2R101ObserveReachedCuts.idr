module DGamma.L2R101ObserveReachedCuts

import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R32PhysicalCuts
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape
import DGamma.L2R100OriginalSuffixGrammar
import DGamma.L2R100RelocatedTape
import DGamma.L2R100ReplayedSuffix
import DGamma.L2R100SuffixRequest
import DGamma.L2R101CheckedWord
import DGamma.L2R101ChildLookup
import DGamma.L2R101ChildMark
import DGamma.L2R101CursorControls
import DGamma.L2R101GrammarRequests
import DGamma.L2R101ObserveChildCuts
import DGamma.L2R101ObservedChildCut
import DGamma.L2R101ObserveGrammarCuts
import DGamma.L2R101PlanAtCut
import DGamma.L2R101ReadCheckedWord

%default total
%unbound_implicits off

||| Use the generated R100 packet word. The suffix grammar belongs to the
||| original tape; its request evidence is transported by R100's own replay.
export
0 observeReachedCuts : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  (seed : Component Bool (\_ => Unit) Unit String) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {root : Nat} -> {moving : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (run : RelocatedTape birth cut) ->
  (0 empty : EmptyChildPayload (relocatedChild run)) -> (0 grammar : OriginalSuffixGrammar (afterActionOccurrence birth)) ->
  NativeCutFacts (ObservedChildCut ne ke seed (relocatedChild run)) (cutPrefix cut)
    (appendTransitions (reachedSegment (physicalPacket (relocatedPacket run))) (suffixTape (relocatedSuffix run)))
observeReachedCuts ne ke seed {root} {moving} birth cut run empty grammar =
  observeChildCuts ne ke seed (relocatedChild run) empty (cutPrefix cut) tail
    (planAtCut True root moving (relocatedChild run))
    (replace {p = CheckedWord segment} (reachedWord (physicalPacket (relocatedPacket run))) (readCheckedWord segment)) ()
    (\past => observeGrammarCuts ne ke seed (relocatedChild run) past (readCheckedWord tail)
      (replace {p = All (\req => SuffixRequest (fst req) (snd req))} (suffixSameWord (relocatedSuffix run)) (grammarRequests grammar)))
  where
    0 segment : Transitions (cutState cut) (removalState (physicalPacket (relocatedPacket run)))
    segment = reachedSegment (physicalPacket (relocatedPacket run))

    0 tail : Transitions (removalState (physicalPacket (relocatedPacket run))) (suffixDestination (relocatedSuffix run))
    tail = suffixTape (relocatedSuffix run)
