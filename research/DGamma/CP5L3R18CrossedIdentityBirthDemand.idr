module DGamma.CP5L3R18CrossedIdentityBirthDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedOriginalRootGuards
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R18CrossedOneMatchedResidence
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18ResidentBirthDemand
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exhaust one direction of A's producer on the actual finite roster:
||| 0 is an observed root, 1 uses the native pair, 2 and 3 have real
||| vestigial certificates, and no higher raw name has a current stamp.
public export
0 l3r18CrossedIdentityBirthDemand : (sideL, sideR : Bool) ->
  {liveL, liveR : GenerationEnvironment Nat} -> {discardedL : List (RegistrationGeneration Nat)} ->
  (0 rosterL : liveL = [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2),
    (2, MkRegistrationGeneration 2 4), (3, MkRegistrationGeneration 3 8)]) ->
  (0 rosterR : liveR = [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2),
    (2, MkRegistrationGeneration 2 4), (3, MkRegistrationGeneration 3 8)]) ->
  (0 two : VestigialEndpointGeneration Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
    (the (DecEq Void) %search) liveL discardedL 2 (DPair.fst (l3r7FixtureReach sideL))) ->
  (0 three : VestigialEndpointGeneration Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
    (the (DecEq Void) %search) liveL discardedL 3 (DPair.fst (l3r7FixtureReach sideL))) ->
  L3R18ResidentBirthDemand l3r14CrossedProtocol (l3r15FixtureCursor sideL) (l3r15FixtureCursor sideR)
    liveL liveR discardedL (renameForward identityNameBijection)
l3r18CrossedIdentityBirthDemand sideL sideR Refl Refl two three = choose
  where
    roster : GenerationEnvironment Nat
    roster = [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2),
              (2, MkRegistrationGeneration 2 4), (3, MkRegistrationGeneration 3 8)]

    0 notRoot : {p : Nat} -> {b : Bool} ->
      {c, d : Component Void (const Unit) Unit Void} ->
      Just (the (Parent Nat) Root, True, c) = Just (ChildOf p, b, d) -> Void
    notRoot Refl impossible

    0 absent : {rest, site : Nat} ->
      lookupCurrentGeneration @{the (DecEq Nat) %search} (S (S (S (S rest)))) roster =
        Just (MkRegistrationGeneration (S (S (S (S rest)))) site) -> Void
    absent Refl impossible

    0 choose : (actor, site, parent : Nat) -> (cell : Fiber Nat Void (const Unit) Unit Void) ->
      (0 current : lookupCurrentGeneration @{the (DecEq Nat) %search} actor roster =
        Just (MkRegistrationGeneration actor site)) ->
      (0 found : lookupFiber @{the (DecEq Nat) %search} actor (registry (DPair.fst (l3r7FixtureReach sideL))) = Just cell) ->
      (0 child : fiberParent cell = ChildOf parent) ->
      (0 ordinary : Not (VestigialEndpointGeneration Nat Void Unit Void (const Unit)
        (the (DecEq Nat) %search) (the (DecEq Void) %search) roster discardedL actor
        (DPair.fst (l3r7FixtureReach sideL)))) ->
      L3R18MatchedResidentBirth l3r14CrossedProtocol (l3r15FixtureCursor sideL) (l3r15FixtureCursor sideR)
        roster roster actor actor site
    choose Z _ parent cell _ found child _ =
      void (notRoot (trans (sym (fst (l3r11CrossedOriginalRootGuards sideL)))
        (trans (cong (map (\f => (fiberParent f, retired f, fiberComponent f))) found)
          (cong (\p => Just (p, retired cell, fiberComponent cell)) child))))
    choose (S Z) site _ _ current _ _ _ =
      replace {p = L3R18MatchedResidentBirth l3r14CrossedProtocol
        (l3r15FixtureCursor sideL) (l3r15FixtureCursor sideR) roster roster 1 1}
        (cong generationBirthOrdinal (justInjective current)) (l3r18CrossedOneMatchedResidence sideL sideR)
    choose (S (S Z)) _ _ _ _ _ _ ordinary = void (ordinary two)
    choose (S (S (S Z))) _ _ _ _ _ _ ordinary = void (ordinary three)
    choose (S (S (S (S rest)))) _ _ _ current _ _ _ = void (absent {rest} current)
