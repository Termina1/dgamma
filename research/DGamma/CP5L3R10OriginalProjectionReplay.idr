module DGamma.CP5L3R10OriginalProjectionReplay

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
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Genuine action-registration replay from the original tape to the native
||| terminal projection. The generation map is identity: no generated
||| occurrence survives for it to transport. Root action origins are not
||| vacuous and preserve their successful tags.
public export
0 l3r10OriginalProjectionReplay : (side : Bool) ->
  ActionRegistrationReplayCorrespondence Nat Void Unit Void (const Unit)
    (DPair.fst (DPair.snd (l3r7FixtureReach side)))
    (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True side)))
l3r10OriginalProjectionReplay side = MkActionRegistrationReplayCorrespondence
  identityRegistrationGenerationBijection
  (\occurrence => DPair.fst (l3r10TerminalActionOrigin side occurrence))
  (\occurrence => fst (DPair.snd (l3r10TerminalActionOrigin side occurrence)))
  (canonicalToOriginal (l3r10CanonicalProjectionRegistrations side))
  (\occurrence => void (impossibleGenerated occurrence))
  (\occurrence => void (impossibleGenerated occurrence))
  where
    0 bad : True = False -> Void
    bad Refl impossible

    0 impossibleGenerated : {child, parent : Nat} -> {component : Component Void (const Unit) Unit Void} ->
      LocatedGeneratedRegistration child parent component (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True side))) -> Void
    impossibleGenerated occurrence = bad (snd (l3r10TerminalControlClass side (generatedRegistrationActionOccurrence occurrence)))
