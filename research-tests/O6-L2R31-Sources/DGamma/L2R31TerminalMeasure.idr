module DGamma.L2R31TerminalMeasure

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.EqOrd
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R7Classifier
import DGamma.L2R8NativeWords
import DGamma.L2R21Episode
import DGamma.L2R22GroupMeasure
import DGamma.L2R23GroupRanks
import DGamma.L2R26WordBirth
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R31CausalAnchor
import DGamma.L2R31TerminalCatalog
import DGamma.L2R31EpisodeScan
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The physical rank in a contiguous root-only route equals its actual
||| catalog position, not merely a lower bound or an assumed target rank.
export
0 rootSpecPhysicalRank : {name, key, world, error : Type} -> {value : key -> Type} ->
  (start : Nat) -> (roots : List (name, Component key value world error)) ->
  (entry : RootCatalogEntry name key world error value) -> (0 member : Elem entry (rootSpecCatalog start roots)) ->
  catalogOrdinal entry = start + length (earlierInCatalog member)
rootSpecPhysicalRank start [] entry member = absurd member
rootSpecPhysicalRank start ((root, comp) :: tail) _ Here = sym (plusZeroRightNeutral start)
rootSpecPhysicalRank start ((root, comp) :: tail) entry (There later) =
  trans (rootSpecPhysicalRank (S start) tail entry later) (plusSuccRightSucc start (length (earlierInCatalog later)))

||| The consecutive specification inherits strict physical order before
||| it is used to calculate the target rank in the actual scan.
export
0 rootSpecSlotOrder : {name, key, world, error : Type} -> {value : key -> Type} ->
  (start : Nat) -> (roots : List (name, Component key value world error)) -> SlotOrder start (rootSpecCatalog start roots)
rootSpecSlotOrder start [] = SlotEnd
rootSpecSlotOrder start ((root, comp) :: tail) = SlotBirth reflexive (rootSpecSlotOrder (S start) tail)

||| All earlier different-anchor births are exactly the authentic prefix;
||| same-anchor earlier births come only from the actual suffix.
export
0 terminalRankFilters : {item : Type} -> (pos : item -> Nat) -> (anchor : Nat -> Maybe Nat) ->
  (prior, suffix : List item) -> (cut, chosen : Nat) -> (0 chosenCut : anchor chosen = Just cut) ->
  (0 before : (x : item) -> (0 member : Elem x prior) -> (pos x < chosen) = True) ->
  (0 different : (x : item) -> (0 member : Elem x prior) -> (anchor (pos x) == Just cut) = False) ->
  (0 each : (x : item) -> (0 member : Elem x suffix) -> anchor (pos x) = Just cut) ->
  (filter (\e => pos e < chosen && anchor (pos e) == anchor chosen) (prior ++ suffix) = filter (\e => pos e < chosen) suffix,
   filter (\e => pos e < chosen && not (anchor (pos e) == anchor chosen)) (prior ++ suffix) = prior)
terminalRankFilters {item} pos anchor prior suffix cut chosen chosenCut before different each =
  case sharedCutFilters pos anchor suffix cut chosen chosenCut each of
    (sameTail, differentTail) =>
      (trans (filterAppend (\e => pos e < chosen && anchor (pos e) == anchor chosen) prior suffix) (trans (cong2 (++) none sameTail) Refl),
       trans (filterAppend (\e => pos e < chosen && not (anchor (pos e) == anchor chosen)) prior suffix) (trans (cong2 (++) allPrior differentTail) (appendNilRightNeutral prior)))
  where
    0 none : filter (\e => pos e < chosen && anchor (pos e) == anchor chosen) prior = []
    none = trans (cong (filter (\e => pos e < chosen && anchor (pos e) == anchor chosen)) (sym (appendNilRightNeutral prior)))
      (filterOrderedSplit (\e => pos e < chosen && anchor (pos e) == anchor chosen) prior [] (\e, member => rewrite before e member in rewrite chosenCut in different e member)
        (\e, absent => absurd absent))
    0 allPrior : filter (\e => pos e < chosen && not (anchor (pos e) == anchor chosen)) prior = prior
    allPrior = filterOrderedSplit (\e => pos e < chosen && not (anchor (pos e) == anchor chosen)) [] prior (\e, absent => absurd absent)
      (\e, member => rewrite before e member in rewrite chosenCut in rewrite different e member in Refl)

||| The physical end of the earlier prefix dominates even its latest root
||| birth's successor. Retain the real different-anchor contribution.
export
0 prefixOrdinalMaximum : {name, key, world, error : Type} -> {value : key -> Type} ->
  (cap : Nat) -> (prior : List (RootCatalogEntry name key world error value)) ->
  (0 early : (entry : RootCatalogEntry name key world error value) -> (0 member : Elem entry prior) -> LT (catalogOrdinal entry) cap) ->
  LTE (fromMaybe 0 (lastReleaseCut (map catalogOrdinal prior))) cap
prefixOrdinalMaximum {name} {key} {world} {error} {value} cap prior early =
  observe (lastReleaseCut (map catalogOrdinal prior)) Refl
  where
    0 mapped : (items : List (RootCatalogEntry name key world error value)) ->
      (0 before : (entry : RootCatalogEntry name key world error value) -> (0 member : Elem entry items) -> LT (catalogOrdinal entry) cap) ->
      (n : Nat) -> (0 hit : Elem n (map catalogOrdinal items)) -> LT n cap
    mapped [] before n hit = absurd hit
    mapped (e :: es) before _ Here = before e Here
    mapped (_ :: es) before n (There hit) = mapped es (\e, mem => before e (There mem)) n hit
    0 observe : (seen : Maybe Nat) -> (0 exact : lastReleaseCut (map catalogOrdinal prior) = seen) -> LTE (fromMaybe 0 seen) cap
    observe Nothing exact = LTEZero
    observe (Just n) exact = boundedExclusiveMaximum cap (map catalogOrdinal prior) (mapped prior early) n exact

||| Consume the actual Prelude max, including the tie case.
export
0 maxKeepsLargerLeft : (left, right : Nat) -> (0 under : LTE right left) -> max left right = left
maxKeepsLargerLeft left right under = observe (left > right) Refl
  where
    0 notGreater : (x, y : Nat) -> (0 seen : (x > y) = False) -> LTE x y
    notGreater Z Z seen = LTEZero
    notGreater Z (S y) seen = LTEZero
    notGreater (S x) Z seen = absurd seen
    notGreater (S x) (S y) seen = LTESucc (notGreater x y seen)
    0 observe : (bit : Bool) -> (0 seen : (left > right) = bit) -> max left right = left
    observe True seen = rewrite seen in Refl
    observe False seen = rewrite seen in antisymmetric under (notGreater left right seen)
