module DGamma.L2R100ReachedWholeTape

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape
import DGamma.L2R100RelocatedTape
import DGamma.L2R100ReplayedSuffix

%default total
%unbound_implicits off

||| Executable physical tape on the successful branch: unchanged prefix,
||| the six retained packet transitions, and the one reached continuation.
public export
reachedWholeTape : {0 first, final : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 original : Transitions first final} -> {0 root : Nat} -> {0 moving : Component Bool (\_ => Unit) Unit String} ->
  {0 birth : LocatedActionOccurrence (OInsert root Root moving) original} -> {0 ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (run : RelocatedTape birth cut) ->
  Transitions first (suffixDestination (relocatedSuffix run))
reachedWholeTape cut run = appendTransitions (cutPrefix cut)
  (appendTransitions (reachedSegment (physicalPacket (relocatedPacket run))) (suffixTape (relocatedSuffix run)))
