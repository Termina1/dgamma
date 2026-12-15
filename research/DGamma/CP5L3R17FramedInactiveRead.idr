module DGamma.CP5L3R17FramedInactiveRead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R16InactiveControlView
import DGamma.CP5L3R16ReadCleanInactive
import DGamma.CP5L3R17RetireInactiveBits
import DGamma.Metatheory
import Data.Maybe

%default total
%unbound_implicits off

||| Reify an actual cell's clean inactive phase, supplying static fields
||| from its frame and inspecting only the remaining two control bits.
public export
0 l3r17FramedInactiveRead :
  (observed : Maybe (Fiber Nat Void (const Unit) Unit Void)) ->
  (cell : Fiber Nat Void (const Unit) Unit Void) -> observed = Just cell ->
  (component : Component Void (const Unit) Unit Void) -> (parent : Parent Nat) -> (mark : Bool) ->
  fiberComponent cell = component -> fiberParent cell = parent ->
  l3r17RetireInactiveBits observed = Just (mark, True) ->
  (table : OwnedTable Void (const Unit) (componentProvisions component) **
    observed = Just (MkFiber component parent mark table (Inactive Nothing)))
l3r17FramedInactiveRead observed cell found component parent mark componentSame parentSame control =
  l3r16ReadCleanInactive observed component parent mark
    (trans (cong l3r16InactiveControlView found) (readBits (trans
      (sym (cong (l3r17RetireInactiveBits {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}) found)) control)))
  where
    0 readBits : l3r17RetireInactiveBits (Just cell) = Just (mark, True) ->
      l3r16InactiveControlView (Just cell) = Just (component, parent, mark, True)
    readBits checked = rewrite componentSame in rewrite parentSame in
      cong (\(retiredFlag, inactive) => Just (component, parent, retiredFlag, inactive)) (justInjective checked)
