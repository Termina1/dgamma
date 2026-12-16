module DGamma.CP5L3R12CrossedRootStamp

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7SiblingRenamings
import Data.List.Elem

%default total
%unbound_implicits off

||| The actual external birth roster has one birth at (root 0, ordinal 0).
||| The sibling generation transposition fixes this stamp, not all stamps.
public export
0 l3r12CrossedRootStamp : (site, actor : Nat) -> (component : Component Void (const Unit) Unit Void) ->
  Elem (site, OInsert actor Root component) [(0, OInsert 0 Root (l3r7FixtureComponent 0)), (16, ORetire 0)] ->
  generationForward (snd l3r7SiblingRenamings) (MkRegistrationGeneration actor site) = MkRegistrationGeneration actor site
l3r12CrossedRootStamp _ _ _ Here = Refl
l3r12CrossedRootStamp site actor component (There later) = void (notTail later Refl)
  where
    0 notTail : {row : (Nat, Action Nat Void (const Unit) Unit Void)} ->
      Elem row [(16, ORetire 0)] -> row = (site, OInsert actor Root component) -> Void
    notTail Here exact = case cong snd exact of Refl impossible
    notTail (There rest) exact = absurd rest
