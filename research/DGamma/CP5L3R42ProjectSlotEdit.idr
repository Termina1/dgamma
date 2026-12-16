module DGamma.CP5L3R42ProjectSlotEdit

import DGamma.CP5L3R42ApplyRootEdit
import DGamma.CP5L3R42ForgetRootSlot
import DGamma.CP5L3R42MarkRetired
import DGamma.CP5L3R42RootBirthSlot
import DGamma.CP5L3R42RootEdit

%default total
%unbound_implicits off

||| Forgetting the authenticated coordinates commutes with the edit used by
||| each side's native read. Retire preserves the slot, and Insert resets it.
public export
0 l3r42ProjectSlotEdit : {component : Type} ->
  (slot, siteL, siteR : Nat) -> (edit : L3R42RootEdit component) ->
  (current : Maybe (L3R42RootBirthSlot component, Bool)) ->
  l3r42ApplyRootEdit id edit (l3r42ForgetRootSlot current) =
  l3r42ForgetRootSlot (l3r42ApplyRootEdit (MkL3R42RootBirthSlot slot siteL siteR) edit current)
l3r42ProjectSlotEdit _ _ _ KeepRoot _ = Refl
l3r42ProjectSlotEdit _ _ _ (InsertRoot _) _ = Refl
l3r42ProjectSlotEdit _ _ _ RetireRoot Nothing = Refl
l3r42ProjectSlotEdit _ _ _ RetireRoot (Just (_, _)) = Refl
l3r42ProjectSlotEdit _ _ _ RemoveRoot _ = Refl
