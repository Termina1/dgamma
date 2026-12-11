module DGamma.L2R47Order

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.Nat
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R35LeafSuffix
import DGamma.L2R33NativeCoverage
import DGamma.L2R39ReleaseCoverage
import DGamma.L2R39ParentStem
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R45Call
import DGamma.L2R45Survivor
import DGamma.L2R45Roots
import DGamma.L2R33LeafBlocks
import DGamma.L2R27Program
import DGamma.L2R36SiblingCells
import DGamma.L2R38Root4Frame
import DGamma.L2R38Root45Cells
import DGamma.L2R39CellReadback
import DGamma.L2R39RosterActivity
import DGamma.L2R39LeafBlock
import DGamma.L2R30LeafFrames
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R30SourceReleaseTail
import DGamma.L2R34Schedule
import DGamma.L2R39ExtendedWindow
import DGamma.L2R47Route
import DGamma.L2R47LeafWindows
import DGamma.L2R47ParentWindow

%default total
%unbound_implicits off

||| Expose the checked physical trace before this exact located Begin.
||| The cut state is dependent on its own prefix, not supplied separately.
public export
0 windowStartCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {0 first, end : SystemState name key value world error} -> {0 whole : Transitions first end} ->
  (old : LocatedOpenEpisodeBlock name key world error value ne ke actor whole) ->
  (cut : SystemState name key value world error ** Transitions first cut)
windowStartCut old = (blockPreStart old ** traceBeforeBlock old)

||| Expose the prefix through Begin and the whole located body, so the
||| next window can use the actual intervening checked segment.
public export
0 windowThroughCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {0 first, end : SystemState name key value world error} -> {0 whole : Transitions first end} ->
  (old : LocatedOpenEpisodeBlock name key world error value ne ke actor whole) ->
  (cut : SystemState name key value world error ** Transitions first cut)
windowThroughCut old = (blockEnd old ** appendTransitions (traceBeforeBlock old)
  (MoreTransitions (beginTransition (blockOpening old)) (blockBody old)))

||| A singleton's located physical cuts compute from its own two
||| checked edges. Reframing preserves those cuts and traces by design.
export
0 readSingletonCuts : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {0 first, start, finish, end : SystemState name key value world error} ->
  (past : Transitions first start) ->
  (life : EmptyLeafLife {name} {key} {world} {error} {value} ne ke [actor] start finish) ->
  (future : Transitions finish end) ->
  (0 noEarly : NoLifecycleBy actor past) -> (0 noLate : NoLifecycleBy actor future) ->
  (0 finishInstalled : installedAt @{ne} actor finish = True) -> (0 finalActive : supportedActiveAt @{ne} actor end = True) ->
  {0 actual : Transitions first end} ->
  (0 exact : appendTransitions past (appendTransitions (leafLifeTrace ne ke life) future) = actual) ->
  (windowStartCut (reframePhysicalBlock (positionSingletonLeaf ne ke actor past life future noEarly noLate finishInstalled finalActive) exact) = (start ** past),
   windowThroughCut (reframePhysicalBlock (positionSingletonLeaf ne ke actor past life future noEarly noLate finishInstalled finalActive) exact) =
     (finish ** appendTransitions past (leafLifeTrace ne ke life)))
readSingletonCuts ne ke _ past (LeafLifeThen _ _ _ LeafLifeDone) future noEarly noLate finishInstalled finalActive exact = (Refl, Refl)
