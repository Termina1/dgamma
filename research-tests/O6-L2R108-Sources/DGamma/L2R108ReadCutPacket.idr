module DGamma.L2R108ReadCutPacket

import Data.DPair
import Data.List
import DGamma.Calculus
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketSlot
import DGamma.L2R108OldSlots
import DGamma.L2R108ChosenSpineRefusal
import DGamma.L2R108OriginalCells
import DGamma.L2R108OriginalCheckedCells
import DGamma.L2R108ReadCutCells
import DGamma.L2R108AlignOriginalCells

%default total
%unbound_implicits off

||| Keep the first shape refusal or both native readings of the actual cut.
export
readCutPacket : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} -> {0 ordinal : Nat} ->
  (owner, child : name) -> (cut : PhysicalCut tape ordinal) ->
  Either (ChosenSpineRefusal owner child oldSlots (cutSuffix cut))
    (OriginalCells owner child (cutSuffix cut), OriginalCheckedCells owner child (cutSuffix cut))
readCutPacket owner child cut = case readCutCells owner child cut of
  Left refusal => Left refusal
  Right cells => Right (cells, alignOriginalCells cells)
