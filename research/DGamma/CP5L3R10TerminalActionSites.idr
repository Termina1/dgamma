module DGamma.CP5L3R10TerminalActionSites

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
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exhaustively identify the action and position of any genuine terminal
||| occurrence. The result supports both replay origins, not only exclusion
||| of an unwanted child or lifecycle action.
public export
0 l3r10TerminalActionSites : (side : Bool) ->
  {action : Action Nat Void (const Unit) Unit Void} ->
  (occurred : LocatedActionOccurrence action (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True side)))) ->
  Either (locatedActionOrdinal occurred = 0, action = OInsert 0 Root (l3r7FixtureComponent 0))
    (locatedActionOrdinal occurred = 1, action = ORetire 0)
l3r10TerminalActionSites side {action} occurred =
  identify (l3r10CheckedWordSite (DPair.snd (DPair.snd (l3r9CrossedProjectedReplay True side)))
      (locatedActionOrdinal occurred) action
      (rawClosingActionAtLocated Nat Void Unit Void (const Unit)
        (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True side))) action occurred)) (terminalWord side)
  where
    0 terminalWord : (side : Bool) -> l3r9CrossedReplayWord True side = [OInsert 0 Root (l3r7FixtureComponent 0), ORetire 0]
    terminalWord False = Refl
    terminalWord True = Refl

    0 consExact : {a : Type} -> {x, y : a} -> {xs, ys : List a} -> (x :: xs) = (y :: ys) -> (x = y, xs = ys)
    consExact Refl = (Refl, Refl)

    0 emptySite : {site : Nat} -> {op : Action Nat Void (const Unit) Unit Void} ->
      L3R10WordSite site [] op -> Void
    emptySite L3R10WordHead impossible
    emptySite (L3R10WordTail _) impossible

    0 identifyTail : {site : Nat} -> {op : Action Nat Void (const Unit) Unit Void} ->
      {ops : List (Action Nat Void (const Unit) Unit Void)} ->
      L3R10WordSite site ops op -> ops = [ORetire 0] -> (S site = 1, op = ORetire 0)
    identifyTail L3R10WordHead word = (Refl, fst (consExact word))
    identifyTail {op} (L3R10WordTail {site = deeper} later) word =
      void (emptySite (replace {p = \ops => L3R10WordSite deeper ops op} (snd (consExact word)) later))

    0 identify : {site : Nat} -> {op : Action Nat Void (const Unit) Unit Void} ->
      {ops : List (Action Nat Void (const Unit) Unit Void)} ->
      L3R10WordSite site ops op -> ops = [OInsert 0 Root (l3r7FixtureComponent 0), ORetire 0] ->
      Either (site = 0, op = OInsert 0 Root (l3r7FixtureComponent 0)) (site = 1, op = ORetire 0)
    identify L3R10WordHead word = Left (Refl, fst (consExact word))
    identify (L3R10WordTail later) word = Right (identifyTail later (snd (consExact word)))
