module DGamma.L2R50SiblingWindows

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30SourceReleaseTail
import DGamma.L2R33LeafBlocks
import DGamma.L2R33NativeCoverage
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R36SiblingCells
import DGamma.L2R38Root4Frame
import DGamma.L2R38Root45Cells
import DGamma.L2R38SupportRoster
import DGamma.L2R39LeafBlock
import DGamma.L2R39CellReadback
import DGamma.L2R39ExtendedWindow
import DGamma.L2R39ParentStem
import DGamma.L2R39RosterActivity
import DGamma.L2R47Route
import DGamma.L2R47Order
import DGamma.L2R47ParentWindow
import DGamma.L2R48BoundWindows
import DGamma.L2R50OrderedSelection
import DGamma.L2R50SiblingContinuation

%default total
%unbound_implicits off

||| Extend an attached parent by the three independent lives. Read its
||| actual post-body gap to the first continuation cut from the same
||| selected block, without re-observing the parent on a closed tape.
export
0 growSiblingParent : {0 cut : SystemState Nat Bool (\key => Unit) Unit String} ->
  (past : Transitions (siblingState 0) cut) -> (lives : SiblingLives cut) ->
  (old : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 past) ->
  (0 absent : NoLifecycleBy 0 (appendTransitions (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childLife lives))
    (appendTransitions (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fourLife lives))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fiveLife lives))))) ->
  (0 active : supportedActiveAt @{fst fixtureDictionaries} 0 (afterFive lives) = True) ->
  (extended : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (extendSiblingBase past lives) **
    gap : Transitions (blockEnd extended) cut **
    past = appendTransitions (DPair.snd (windowThroughCut extended)) gap)
growSiblingParent past lives old absent active =
  (nativeParentExtension old (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childLife lives))
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fourLife lives))
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fiveLife lives)) absent active **
  traceAfterBlock old **
  trans (sym (blockDecomposition old))
    (sym (appendTransitionsAssociative (traceBeforeBlock old)
      (MoreTransitions (beginTransition (blockOpening old)) (blockBody old)) (traceAfterBlock old))))

||| Only Parent0 occupies a lifecycle position before the continuation;
||| prove the exclusion by real routed coverage, not a word lookup.
export
0 noOutsideParentBeforeLives : (base : SiblingRouteBasis) -> (actor : Nat) -> (0 apart : Not (actor = 0)) ->
  NoLifecycleBy actor (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base)))
noOutsideParentBeforeLives base actor apart = noOutsideActorLife (noActorInOnly apart)
  (coverRoutedPrefix {order = [0]} Here (returnedRelease base))
