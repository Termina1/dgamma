module DGamma.CP5L3R11CrossedRosterCoupling

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7SiblingRenamings
import DGamma.Metatheory
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| For the native four-stamp roster, the proposed name and stamp maps commute
||| with every lookup, with no exception at the two crossed names. Covers all
||| Nat selectors, not just the mapped 1 row.
public export
0 l3r11CrossedRosterCoupling : (actor : Nat) ->
  lookupCurrentGeneration @{the (DecEq Nat) %search} (renameForward (fst l3r7SiblingRenamings) actor)
    [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2),
     (2, MkRegistrationGeneration 2 4), (3, MkRegistrationGeneration 3 8)] =
  map (generationForward (snd l3r7SiblingRenamings))
    (lookupCurrentGeneration @{the (DecEq Nat) %search} actor
      [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2),
       (2, MkRegistrationGeneration 2 4), (3, MkRegistrationGeneration 3 8)])
l3r11CrossedRosterCoupling Z = Refl
l3r11CrossedRosterCoupling (S Z) = Refl
l3r11CrossedRosterCoupling (S (S Z)) = Refl
l3r11CrossedRosterCoupling (S (S (S Z))) = Refl
l3r11CrossedRosterCoupling (S (S (S (S _)))) = Refl
