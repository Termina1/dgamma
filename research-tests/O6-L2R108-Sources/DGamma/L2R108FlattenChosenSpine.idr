module DGamma.L2R108FlattenChosenSpine

import Data.List
import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R108ChosenCell
import DGamma.L2R108ChosenSpine
import DGamma.L2R108OldSlots
import DGamma.L2R108OriginalCells

%default total
%unbound_implicits off

||| Flatten only the five admitted old slots, retaining the tape index.
export
flattenChosenSpine : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  {0 owner, child : name} -> {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  ChosenSpine owner child oldSlots tape -> OriginalCells owner child tape
flattenChosenSpine (ChosenNext a ins born (ChosenNext b begin opened (ChosenNext c finish finished
    (ChosenNext d retire retired (ChosenNext e remove removed (ChosenEnd z)))))) =
  FiveCells a b c d e z ins begin finish retire remove born opened finished retired removed
