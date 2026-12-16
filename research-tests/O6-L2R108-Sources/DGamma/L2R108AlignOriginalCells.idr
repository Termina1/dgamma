module DGamma.L2R108AlignOriginalCells

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketExpectedTag
import DGamma.L2R108ChosenAction
import DGamma.L2R108ChosenCell
import DGamma.L2R108ChosenPayload
import DGamma.L2R108CellLabel
import DGamma.L2R108EmptyPayload
import DGamma.L2R108NativeDecisions
import DGamma.L2R108CheckedOnCell
import DGamma.L2R108OriginalCells
import DGamma.L2R108OriginalCheckedCells

%default total
%unbound_implicits off

||| Re-express the old native equations after label matching, without a new trial.
export
alignOriginalCells : {name, key, world, error : Type} -> {value : key -> Type} ->
  {owner, child : name} -> {0 a, z : SystemState name key value world error} -> {0 core : Transitions a z} ->
  OriginalCells owner child core -> OriginalCheckedCells owner child core
alignOriginalCells {owner} {child} (FiveCells a b c d e z ins begin finish retire remove insSeen beginSeen finishSeen retireSeen removeSeen) =
  case cellBirthLabel (actionForm insSeen) (emptyPayload insSeen) of
    Element comp seen => FiveChecked a b c d e z ins begin finish retire remove comp (snd seen) (fst seen)
      (checkedOnCell ins (OInsert child (ChildOf owner) comp) OInsertTag (fst seen) (tagMatch insSeen))
      (checkedOnCell begin (LBegin owner) LBeginTag (beginLabel (actionForm beginSeen)) (tagMatch beginSeen))
      (checkedOnCell finish (LAdvance owner) LFinishTag (finishLabel (actionForm finishSeen)) (tagMatch finishSeen))
      (checkedOnCell retire (ORetire child) ORetireTag (retireLabel (actionForm retireSeen)) (tagMatch retireSeen))
      (checkedOnCell remove (ORemove child) ORemoveTag (removeLabel (actionForm removeSeen)) (tagMatch removeSeen))
  where
    0 beginLabel : {0 op : Action name key value world error} -> ChosenAction owner child OwnerBegin op -> op = LBegin owner
    beginLabel ChosenBegin = Refl
    0 finishLabel : {0 op : Action name key value world error} -> ChosenAction owner child OwnerFinish op -> op = LAdvance owner
    finishLabel ChosenFinish = Refl
    0 retireLabel : {0 op : Action name key value world error} -> ChosenAction owner child ChildRetire op -> op = ORetire child
    retireLabel ChosenRetire = Refl
    0 removeLabel : {0 op : Action name key value world error} -> ChosenAction owner child ChildRemove op -> op = ORemove child
    removeLabel ChosenRemove = Refl
