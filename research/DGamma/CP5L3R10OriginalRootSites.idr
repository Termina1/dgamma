module DGamma.CP5L3R10OriginalRootSites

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
import DGamma.CP5L3R10WordSiteLaws
import DGamma.CP5L3R10ConsumeSiteLaw
import DGamma.CP5L3R10LocateCheckedWordSite
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Build the actual original root Insert and Retire locations from their
||| checked physical sites. These are native origins for the terminal pair.
public export
0 l3r10OriginalRootSites : (side : Bool) -> (retirement : Bool) ->
  (occurred : LocatedActionOccurrence
    (if retirement then ORetire 0 else OInsert 0 Root (l3r7FixtureComponent 0))
    (DPair.fst (DPair.snd (l3r7FixtureReach side))) **
    locatedActionOrdinal occurred = if retirement then 16 else 0)
l3r10OriginalRootSites side retirement =
  l3r10LocateCheckedWordSite (DPair.snd (DPair.snd (l3r7FixtureReach side))) (wordSite side retirement)
  where
    0 wordSite : (order, retire : Bool) ->
      L3R10WordSite (if retire then 16 else 0) (l3r7FixtureWord order)
        (if retire then ORetire 0 else OInsert 0 Root (l3r7FixtureComponent 0))
    wordSite order False = L3R10WordHead
    wordSite False True =
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordHead
    wordSite True True =
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordTail $ L3R10WordTail $ L3R10WordTail $ L3R10WordTail $
      L3R10WordHead
