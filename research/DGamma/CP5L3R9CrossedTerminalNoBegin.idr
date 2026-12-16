module DGamma.CP5L3R9CrossedTerminalNoBegin

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R9CrossedProjectedReplay
import DGamma.CP5L3R9CrossedReplayWord
import DGamma.CP5RawClosingRankSpike
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| No L-Begin at any physical ordinal of either actual two-edge terminal
||| projection. This concerns the terminal projections, not deletion runs.
export
0 l3r9CrossedTerminalNoBegin : (order : Bool) -> (actor, ordinal : Nat) ->
  rawClosingActionAt Nat Void Unit Void (const Unit) ordinal
    (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True order))) = Just (LBegin actor) -> Void
l3r9CrossedTerminalNoBegin False actor Z readback = case readback of Refl impossible
l3r9CrossedTerminalNoBegin False actor (S Z) readback = case readback of Refl impossible
l3r9CrossedTerminalNoBegin False actor (S (S later)) readback = case readback of Refl impossible
l3r9CrossedTerminalNoBegin True actor Z readback = case readback of Refl impossible
l3r9CrossedTerminalNoBegin True actor (S Z) readback = case readback of Refl impossible
l3r9CrossedTerminalNoBegin True actor (S (S later)) readback = case readback of Refl impossible
