module DGamma.CP5L3R10ProjectionOriginExact

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R9CrossedReplayWord
import DGamma.CP5L3R9CrossedProjectedReplay
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5L3R10CheckedWordSite
import DGamma.CP5L3R10WordSite
import DGamma.CP5L3R10TerminalActionSites
import DGamma.CP5L3R10OriginalRootSites
import DGamma.CP5L3R10RootActionTag
import DGamma.CP5L3R10TerminalActionOrigin
import DGamma.CP5L3R10TerminalControlClass
import DGamma.CP5L3R10CanonicalProjectionRegistrations
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5L3R10OriginalProjectionReplay
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The registration projection and the genuine action replay select the same
||| origin on the exact native tapes. In this example the projected generated
||| domain is empty; the root action replay is checked separately.
export
0 l3r10ProjectionOriginExact : (side : Bool) ->
  AuthenticatedCanonicalRegistrationMap Nat Void Unit Void (const Unit)
    (DPair.fst (DPair.snd (l3r7FixtureReach side)))
    (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True side)))
    [MkRegistrationGeneration 3 8, MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4]
    (l3r10CanonicalProjectionRegistrations side) (l3r10OriginalProjectionReplay side)
l3r10ProjectionOriginExact side = MkAuthenticatedCanonicalRegistrationMap (\occurrence => Refl)
