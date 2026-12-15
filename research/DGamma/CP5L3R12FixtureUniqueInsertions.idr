module DGamma.CP5L3R12FixtureUniqueInsertions

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R10CheckedWordSite
import DGamma.CP5L3R10ConsumeSiteLaw
import DGamma.CP5L3R10WordSiteLaws
import DGamma.CP5L3R12FixtureBirthOrdinal
import DGamma.CP5L3R12FixtureInsertionLaws
import DGamma.CP5L3R12FixtureInsertionSiteLaw
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Both genuine occurrence packets are read back on the same checked tape.
||| Raw-site exhaustiveness makes their ordinal independent of parent,
||| component, and dependent occurrence-proof identity.
public export
0 l3r12FixtureUniqueInsertions : (side : Bool) -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} -> {tape : Transitions first end} ->
  L3R7CheckedWord (the (DecEq Nat) %search) keyEq (l3r7FixtureWord side) tape ->
  UniqueRawNameInsertions Nat Void Unit Void (const Unit) (the (DecEq Nat) %search) keyEq tape
l3r12FixtureUniqueInsertions side {tape} native = MkUniqueRawNameInsertions
  (\actor, parentL, parentR, componentL, componentR, birthL, birthR =>
    justInjective (trans (sym (birthOrdinal actor parentL componentL birthL)) (birthOrdinal actor parentR componentR birthR)))
  where
    0 birthOrdinal : (actor : Nat) -> (parent : Parent Nat) -> (component : Component Void (const Unit) Unit Void) ->
      (birth : LocatedActionOccurrence (OInsert actor parent component) tape) ->
      l3r12FixtureBirthOrdinal actor = Just (locatedActionOrdinal birth)
    birthOrdinal actor parent component birth = l3r10ConsumeSiteLaw {start = 0}
      (l3r10CheckedWordSite native (locatedActionOrdinal birth) (OInsert actor parent component)
        (rawClosingActionAtLocated Nat Void Unit Void (const Unit) tape (OInsert actor parent component) birth))
      (l3r12FixtureInsertionLaws side)
