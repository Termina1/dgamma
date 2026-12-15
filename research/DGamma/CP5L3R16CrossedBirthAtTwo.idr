module DGamma.CP5L3R16CrossedBirthAtTwo

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R10CheckedWordSite
import DGamma.CP5L3R10WordSite
import DGamma.CP5L3R16WordSiteUnique
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Any authentic generated occurrence at stamp 2@4 carries the actual
||| Child2 component. The checked word fixes its action, not just its ordinal.
public export
0 l3r16CrossedBirthAtTwo : (side : Bool) ->
  {child, parent : Nat} -> {component : Component Void (const Unit) Unit Void} ->
  (birth : LocatedGeneratedRegistration child parent component (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
  registrationGeneration birth = MkRegistrationGeneration 2 4 ->
  OInsert child (ChildOf parent) component = OInsert 2 (ChildOf 0) (l3r7FixtureComponent 2)
l3r16CrossedBirthAtTwo side {child} {parent} {component} birth exact =
  l3r16WordSiteUnique
    (replace {p = \n => L3R10WordSite n (l3r7FixtureWord side) (OInsert child (ChildOf parent) component)}
      (cong generationBirthOrdinal exact)
      (l3r10CheckedWordSite (DPair.snd (DPair.snd (l3r7FixtureReach side))) (registrationOrdinal birth)
        (OInsert child (ChildOf parent) component)
        (rawClosingActionAtLocated Nat Void Unit Void (const Unit) (DPair.fst (DPair.snd (l3r7FixtureReach side)))
          (OInsert child (ChildOf parent) component) (generatedRegistrationActionOccurrence birth))))
    (L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordHead)
