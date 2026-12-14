module DGamma.L2R60RosterNativeOwnerMaps

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R35LeafSuffix
import DGamma.L2R44CanonicalRun
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R53NativePublisher
import DGamma.L2R57ChildLife
import DGamma.L2R58PublisherChildRoster
import DGamma.L2R59OpenedFourOnReturn
import DGamma.L2R60OpenedFiveOnRoster
import DGamma.L2R60ChildOpenedRead
import DGamma.L2R60OwnerEffectShape
import DGamma.L2R60PublisherFinishMap
import DGamma.L2R60NativeMapSpine

import Data.DPair
import Data.List.Elem
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R35EmptyLeafRules
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R16AnchorStates
import DGamma.L2R34Native
import DGamma.L2R57ChildFrame
import DGamma.CP3
import DGamma.L2R27Program
import DGamma.L2R53TotalChecker
import DGamma.L2R54CheckedRootFive
import DGamma.L2R54PublicationTape
import DGamma.L2R54ReturnedRootFiveBase
import Data.Fin
import DGamma.L2R44SourceChoice
import DGamma.L2R53CanonicalCall
import DGamma.L2R53BaseTotal
import DGamma.L2R54LastRoot
import Data.List.Quantifiers
import DGamma.L2R23ChainWord
import DGamma.L2R31QuietPrefix
import DGamma.L2R53ReleaseTotal
import DGamma.L2R53PrefixTotal
import Data.Nat
import Decidable.Decidable
import DGamma.L2R30LeafFrames
import DGamma.L2R41ReleaseScript
import DGamma.L2R42NormalWord
import DGamma.L2R41ReleasePhase
import DGamma.L2R42Anchor
import DGamma.L2R45Source
import DGamma.L2R56PublisherSingleton
import DGamma.L2R56CheckedFour
import DGamma.L2R56FiveRetention
import DGamma.L2R56ReturnedPublishers
import DGamma.L2R57ActualChildLife
import DGamma.L2R58PublisherChildTape

%default total
%unbound_implicits off

||| The six real roster edges: Begin is identity, the two nonempty
||| Finishes publish, and the Child3 Finish reads a proven empty program.
export
0 rosterNativeOwnerMaps : {source : Registry Nat Bool (\_ => Unit) Unit String} -> {word : List Nat} ->
  (actual : CanonicalReleaseReturn publishingReadySource) ->
  (route : ReleaseRoute (fst fixtureDictionaries) (snd fixtureDictionaries) () source word
    [(4, publishingRoot True), (5, publishingRoot False)] (canonicalDestination publishingReadySource actual)) ->
  (five : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
  (four : PublishedRootLife 4 True (pubEnd five)) ->
  (child : ChildThreeLife (pubEnd four)) ->
  NativeMapSpine (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster five four child))
rosterNativeOwnerMaps actual route five four child =
  NativeMapNext (KeepsEffect (\_ => Refl))
    (NativeMapNext (publisherFinishShape 5 False (pubOpened five) (openedFiveRowOnRoster route five))
      (NativeMapNext (KeepsEffect (\_ => Refl))
        (NativeMapNext (publisherFinishShape 4 True (pubOpened four) (openedFourRowOnReturn route five four))
          (childMaps (childPair child)))))
  where
    0 childMaps : {0 last : SystemState Nat Bool (\_ => Unit) Unit String} ->
      (pair : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] (pubEnd four) last) ->
      NativeMapSpine (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) pair)
    childMaps pair = inspectPair
      (\_, checked => NativeMapSpine (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) checked))
      pair (\opened, _, began, _ => NativeMapNext (KeepsEffect (\_ => Refl))
        (NativeMapNext (KeepsEffect (\state => rewrite childOpenedRead actual five four opened began in Refl)) NativeMapEnd))
      where
        0 inspectPair : {name, key, world, error : Type} -> {value : key -> Type} ->
          {ne : DecEq name} -> {ke : DecEq key} -> {who : name} -> {0 first, last : SystemState name key value world error} ->
          (goal : (0 last : SystemState name key value world error) -> EmptyLeafLife ne ke [who] first last -> Type) ->
          (run : EmptyLeafLife ne ke [who] first last) ->
          (one : (0 opened, through : SystemState name key value world error) ->
            (0 began : checkedApplyAction @{ne} @{ke} (LBegin who) first = Just (LBeginTag, opened)) ->
            (0 finished : checkedApplyAction @{ne} @{ke} (LAdvance who) opened = Just (LFinishTag, through)) ->
            goal through (LeafLifeThen {opened} {finished = through} who began finished LeafLifeDone)) -> goal last run
        inspectPair {name} {key} {world} {error} {value} {ne} {ke} goal
          (LeafLifeThen {opened} {finished} actor began ended trailing) one = close trailing
          where
            0 close : {0 end : SystemState name key value world error} -> (tail : EmptyLeafLife ne ke [] finished end) ->
              goal end (LeafLifeThen {opened} {finished} actor began ended tail)
            close LeafLifeDone = one opened finished began ended
