module DGamma.L2R108ReadCutCells

import Data.List
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketSlot
import DGamma.L2R108ChosenSpine
import DGamma.L2R108ChosenSpineRefusal
import DGamma.L2R108ReadChosenSpine
import DGamma.L2R108OldSlots
import DGamma.L2R108OriginalCells
import DGamma.L2R108FlattenChosenSpine

%default total
%unbound_implicits off

||| Read the real physical cut's suffix and matching availability together.
export
readCutCells : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} -> {0 ordinal : Nat} ->
  (owner, child : name) -> (cut : PhysicalCut tape ordinal) ->
  Either (ChosenSpineRefusal owner child oldSlots (cutSuffix cut)) (OriginalCells owner child (cutSuffix cut))
readCutCells owner child cut = case readChosenSpine owner child oldSlots (cutSuffix cut) (cutTrail cut) of
  Left refusal => Left refusal
  Right spine => Right (flattenChosenSpine spine)
