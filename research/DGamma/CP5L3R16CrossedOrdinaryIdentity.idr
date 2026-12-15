module DGamma.CP5L3R16CrossedOrdinaryIdentity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R16CrossedInactiveReadback
import DGamma.CP5L3R16ExpectedInactive
import DGamma.CP5L3R16InactiveControlRelates
import DGamma.CP5L3R16InactiveControlView
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Both originals have ordinary endpoint equivalence under identity. This
||| establishes all-name controls; no vestigial row or history field is used.
public export
0 l3r16CrossedOrdinaryIdentity : (sideL, sideR : Bool) ->
  SystemEquivalentByRenaming Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search) identityNameBijection
    (DPair.fst (l3r7FixtureReach sideL)) (DPair.fst (l3r7FixtureReach sideR))
l3r16CrossedOrdinaryIdentity sideL sideR = MkSystemEquivalentByRenaming
  (sameUnit (worldState (DPair.fst (l3r7FixtureReach sideL))) (worldState (DPair.fst (l3r7FixtureReach sideR))))
  (\_, key => absurd key) (\actor => l3r16InactiveControlRelates
    (lookupFiber @{the (DecEq Nat) %search} actor (registry (DPair.fst (l3r7FixtureReach sideL))))
    (lookupFiber @{the (DecEq Nat) %search} actor (registry (DPair.fst (l3r7FixtureReach sideR))))
    (trans (l3r16CrossedInactiveReadback sideL actor) (sym (l3r16CrossedInactiveReadback sideR actor)))
    (replace {p = \row => (case row of
        Nothing => True
        Just (_, _, _, inactive) => inactive) = True}
      (sym (l3r16CrossedInactiveReadback sideL actor)) (expectedReady actor)))
  where
    0 sameUnit : (left, right : Unit) -> left = right
    sameUnit () () = Refl

    0 expectedReady : (actor : Nat) -> (case l3r16ExpectedInactive actor of
      Nothing => True
      Just (_, _, _, inactive) => inactive) = True
    expectedReady Z = Refl
    expectedReady (S Z) = Refl
    expectedReady (S (S Z)) = Refl
    expectedReady (S (S (S Z))) = Refl
    expectedReady (S (S (S (S _)))) = Refl
