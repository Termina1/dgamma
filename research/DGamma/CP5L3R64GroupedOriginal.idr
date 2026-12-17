module DGamma.CP5L3R64GroupedOriginal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61Run
import DGamma.CP5L3R62Inventory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| One original's projected run after stable grouping of one actor.
||| The remainder keeps its defined run and a bridge to the actual
||| original endpoint, never a new physical suffix.
public export
record L3R64GroupedOriginal
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key)
  {first, last : SystemState name key value world error} (whole : Transitions first last)
  (actor : name) (source : EffectState name key value world) where
  constructor MkL3R64GroupedOriginal
  0 groupWord : List (L3R61Forward whole)
  0 groupSelected : List (L3R61Forward whole)
  0 groupRemaining : List (L3R61Forward whole)
  0 groupCut : EffectState name key value world
  0 groupImage : EffectState name key value world
  0 groupInventory : L3R62Inventory nameEq keyEq whole whole groupWord
  0 groupPartition : L3R61Partition actor groupWord groupSelected groupRemaining
  0 groupBlockRun : L3R61Run whole groupSelected source groupCut
  0 groupRemainingRun : L3R61Run whole groupRemaining groupCut groupImage
  0 groupPhysicalBridge : EffectStateRelated keyEq groupImage (projectEffectState @{nameEq} last)
