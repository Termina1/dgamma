module DGamma.CP5L3R10TerminalStageElimination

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
import DGamma.CP5L3R10TerminalControlClass
import DGamma.CP5L3R10LocateGeneratorEdge
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| On the terminal native replay no iterator stage exists: its required
||| actual L-Advance edge would contradict the terminal control classifier.
public export
0 l3r10TerminalStageElimination : (side : Bool) -> (actor : Nat) ->
  IteratorStage Nat Void Unit Void (const Unit) actor
    (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True side))) -> Void
l3r10TerminalStageElimination side _
  (StageFromAdvance {before} {afterState} nameEq keyEq selected tag checked occurs fiber found remaining acc view life step rest suffix) =
  case l3r10LocateGeneratorEdge (Fired {before} {afterState} nameEq keyEq (LAdvance selected) tag checked)
    (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True side))) occurs of
    (located ** _) => contradiction (fst (l3r10TerminalControlClass side located))
  where
    0 contradiction : True = False -> Void
    contradiction Refl impossible
