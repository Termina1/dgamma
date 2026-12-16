module DGamma.CP5L3R10TerminalActionOrigin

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

||| Pair each actual terminal root action with its same-action same-tag native
||| original. The ordinal transport is 0<-0 for Insert and 1<-16 for Retire.
public export
0 l3r10TerminalActionOrigin : (side : Bool) ->
  {action : Action Nat Void (const Unit) Unit Void} ->
  (occurred : LocatedActionOccurrence action (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True side)))) ->
  (origin : LocatedActionOccurrence action (DPair.fst (DPair.snd (l3r7FixtureReach side))) **
    (transitionTag (locatedTransition origin) = transitionTag (locatedTransition occurred),
      Either (locatedActionOrdinal occurred = 0, locatedActionOrdinal origin = 0)
        (locatedActionOrdinal occurred = 1, locatedActionOrdinal origin = 16)))
l3r10TerminalActionOrigin side occurred =
  case l3r10TerminalActionSites side occurred of
    Left (ordinal, sameAction) => pair occurred False ordinal sameAction
    Right (ordinal, sameAction) => pair occurred True ordinal sameAction
  where
    0 pair : {act : Action Nat Void (const Unit) Unit Void} ->
      (terminal : LocatedActionOccurrence act (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True side)))) ->
      (retire : Bool) -> (0 terminalSite : locatedActionOrdinal terminal = if retire then 1 else 0) ->
      (0 actionExact : act = if retire then ORetire 0 else OInsert 0 Root (l3r7FixtureComponent 0)) ->
      (origin : LocatedActionOccurrence act (DPair.fst (DPair.snd (l3r7FixtureReach side))) **
        (transitionTag (locatedTransition origin) = transitionTag (locatedTransition terminal),
          Either (locatedActionOrdinal terminal = 0, locatedActionOrdinal origin = 0)
            (locatedActionOrdinal terminal = 1, locatedActionOrdinal origin = 16)))
    pair terminal False terminalSite actionExact = case actionExact of
      Refl => case l3r10OriginalRootSites side False of
        (origin ** originalSite) => (origin **
          (trans (l3r10RootActionTag False origin) (sym (l3r10RootActionTag False terminal)), Left (terminalSite, originalSite)))
    pair terminal True terminalSite actionExact = case actionExact of
      Refl => case l3r10OriginalRootSites side True of
        (origin ** originalSite) => (origin **
          (trans (l3r10RootActionTag True origin) (sym (l3r10RootActionTag True terminal)), Right (terminalSite, originalSite)))
