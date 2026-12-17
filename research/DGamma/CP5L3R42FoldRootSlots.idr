module DGamma.CP5L3R42FoldRootSlots

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R42ApplyRootEdit
import DGamma.CP5L3R42ExternalRootEdit
import DGamma.CP5L3R42RootBirthSlot
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Executable per-key scan of the exact paired spine. A skip advances only
||| its physical counter. A match advances both counters and the shared slot.
||| The public original-tape law starts with all three counters zero and no
||| live slot; the accumulator here also permits a scan over a suffix.
public export
l3r42FoldRootSlots :
  {name, key, world, error : Type} -> {value : key -> Type} -> (nameEq : DecEq name) ->
  {0 startL, endL, startR, endR : SystemState name key value world error} ->
  {0 tapeL : Transitions startL endL} -> {0 tapeR : Transitions startR endR} ->
  SameExternalOrchestration nameEq tapeL tapeR -> (selected : name) ->
  (slot, siteL, siteR : Nat) -> Maybe (L3R42RootBirthSlot (Component key value world error), Bool) ->
  Maybe (L3R42RootBirthSlot (Component key value world error), Bool)
l3r42FoldRootSlots nameEq SameExternalOrchestrationEnd selected slot siteL siteR current = current
l3r42FoldRootSlots nameEq (SkipLeftInternal _ _ _ later) selected slot siteL siteR current =
  l3r42FoldRootSlots nameEq later selected slot (S siteL) siteR current
l3r42FoldRootSlots nameEq (SkipRightInternal _ _ _ later) selected slot siteL siteR current =
  l3r42FoldRootSlots nameEq later selected slot siteL (S siteR) current
l3r42FoldRootSlots nameEq (MatchExternalInput action _ _ _ _ _ _ _ _ later) selected slot siteL siteR current =
  l3r42FoldRootSlots nameEq later selected (S slot) (S siteL) (S siteR)
    (l3r42ApplyRootEdit (MkL3R42RootBirthSlot slot siteL siteR)
      (l3r42ExternalRootEdit action (decEq @{nameEq} selected (actionOwner action))) current)
