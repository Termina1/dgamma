module DGamma.CP5L3R10CrossedRetirementLocation

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R9LocateOrdinalReadback
import DGamma.CP5RawClosingRankSpike
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Reify a checked physical action readback on the original fixture, without
||| building a second trace or searching any registration correspondence.
public export
0 l3r10CrossedRetirementLocation :
  (order : Bool) -> (site, actor : Nat) ->
  (0 readback : rawClosingActionAt Nat Void Unit Void (const Unit) site
    (DPair.fst (DPair.snd (l3r7FixtureReach order))) = Just (ORetire actor)) ->
  (located : LocatedActionOccurrence (ORetire actor)
    (DPair.fst (DPair.snd (l3r7FixtureReach order))) ** locatedActionOrdinal located = site)
l3r10CrossedRetirementLocation order site actor readback =
  l3r9LocateOrdinalReadback (DPair.fst (DPair.snd (l3r7FixtureReach order))) site (ORetire actor) readback
