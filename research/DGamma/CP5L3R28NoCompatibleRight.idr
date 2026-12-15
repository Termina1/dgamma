module DGamma.CP5L3R28NoCompatibleRight

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R16InactiveControlView
import DGamma.CP5L3R27OrdinaryStaticFields
import DGamma.CP5L3R27RejectMixedParents
import DGamma.CP5L3R28RightInactiveReadback
import DGamma.CP5L3R28RightReach
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Inspect every possible image, without constraining the chosen map.
||| Root 0 fails parent relatedness; child 2 has a different component.
||| The other names have no right row at all.
public export
0 l3r28NoCompatibleRight : (actor : Nat) -> (raw : NameBijection Nat) ->
  (leftCell, rightCell : Fiber Nat Void (const Unit) Unit Void) ->
  fiberParent leftCell = ChildOf 0 -> fiberComponent leftCell = l3r7FixtureComponent 1 ->
  lookupFiber @{the (DecEq Nat) %search} actor (registry (DPair.fst l3r28RightReach)) = Just rightCell ->
  FiberRelatedBy raw leftCell rightCell -> Void
l3r28NoCompatibleRight Z raw leftCell rightCell child _ found related =
  l3r27RejectMixedParents related (Left (child, sym (cong (fst . snd)
    (justInjective (trans (sym (l3r28RightInactiveReadback Z)) (cong l3r16InactiveControlView found))))))
l3r28NoCompatibleRight (S Z) _ _ _ _ _ found _ =
  case trans (sym (l3r28RightInactiveReadback 1)) (cong l3r16InactiveControlView found) of Refl impossible
l3r28NoCompatibleRight (S (S Z)) raw leftCell rightCell _ longer found related =
  unequal (trans (sym longer) (trans (fst (l3r27OrdinaryStaticFields related))
    (sym (cong fst (justInjective (trans (sym (l3r28RightInactiveReadback 2))
      (cong l3r16InactiveControlView found)))))))
  where
    0 unequal : l3r7FixtureComponent 1 = l3r7FixtureComponent 2 -> Void
    unequal same = case cong (\comp => length (componentProgram comp)) same of Refl impossible
l3r28NoCompatibleRight (S (S (S rest))) _ _ _ _ _ found _ =
  case trans (sym (l3r28RightInactiveReadback (S (S (S rest))))) (cong l3r16InactiveControlView found) of Refl impossible
