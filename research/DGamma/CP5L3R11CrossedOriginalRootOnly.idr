module DGamma.CP5L3R11CrossedOriginalRootOnly

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R10CheckedWordSite
import DGamma.CP5L3R10ConsumeSiteLaw
import DGamma.CP5L3R10WordSite
import DGamma.CP5L3R10WordSiteLaws
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exhaust the root insertion domain on each ORIGINAL tape, not a projected
||| or assumed canonical word. The only possible name and site are 0 and 0.
public export
0 l3r11CrossedOriginalRootOnly : (side : Bool) ->
  {actor : Nat} -> {component : Component Void (const Unit) Unit Void} ->
  (birth : LocatedActionOccurrence (OInsert actor Root component) (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
  (actor = 0, locatedActionOrdinal birth = 0)
l3r11CrossedOriginalRootOnly side {actor} {component} birth =
  l3r10ConsumeSiteLaw {start = 0}
    (l3r10CheckedWordSite (DPair.snd (DPair.snd (l3r7FixtureReach side)))
      (locatedActionOrdinal birth) (OInsert actor Root component)
      (rawClosingActionAtLocated Nat Void Unit Void (const Unit)
        (DPair.fst (DPair.snd (l3r7FixtureReach side))) (OInsert actor Root component) birth))
    (laws side) actor Refl
  where
    rootName : Action Nat Void (const Unit) Unit Void -> Maybe Nat
    rootName (OInsert owner Root _) = Just owner
    rootName _ = Nothing

    0 reject : {site : Nat} -> (owner : Nat) -> (the (Maybe Nat) Nothing) = Just owner -> (owner = 0, site = 0)
    reject owner Refl impossible

    0 good : (owner : Nat) -> (the (Maybe Nat) (Just 0)) = Just owner -> (owner = 0, the Nat 0 = 0)
    good _ exact = (sym (justInjective exact), Refl)

    0 laws : (side : Bool) -> L3R10WordSiteLaws
      (\site, action => (owner : Nat) -> rootName action = Just owner -> (owner = 0, site = 0))
      0 (l3r7FixtureWord side)
    laws False = L3R10WordLawsNext good $
      L3R10WordLawsNext reject $ L3R10WordLawsNext reject $ L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $ L3R10WordLawsNext reject $ L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $ L3R10WordLawsNext reject $ L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $ L3R10WordLawsNext reject $ L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $ L3R10WordLawsNext reject $ L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $ L3R10WordLawsNext reject $ L3R10WordLawsNext reject $ L3R10WordLawsEnd
    laws True = L3R10WordLawsNext good $
      L3R10WordLawsNext reject $ L3R10WordLawsNext reject $ L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $ L3R10WordLawsNext reject $ L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $ L3R10WordLawsNext reject $ L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $ L3R10WordLawsNext reject $ L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $ L3R10WordLawsNext reject $ L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $ L3R10WordLawsNext reject $ L3R10WordLawsNext reject $ L3R10WordLawsEnd
