module DGamma.CP5L3R10TerminalControlClass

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
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| On the actual terminal projection all located actions are external root
||| controls: neither lifecycle execution nor generated registration.
public export
0 l3r10TerminalControlClass : (side : Bool) ->
  {action : Action Nat Void (const Unit) Unit Void} ->
  LocatedActionOccurrence action (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True side))) ->
  (isLifecycleAction action = False, isGeneratedRegistrationAction action = False)
l3r10TerminalControlClass side occurred = case l3r10TerminalActionSites side occurred of
  Left (_, sameAction) => (cong isLifecycleAction sameAction, cong isGeneratedRegistrationAction sameAction)
  Right (_, sameAction) => (cong isLifecycleAction sameAction, cong isGeneratedRegistrationAction sameAction)
