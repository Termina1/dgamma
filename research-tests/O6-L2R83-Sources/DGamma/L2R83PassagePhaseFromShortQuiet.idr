module DGamma.L2R83PassagePhaseFromShortQuiet

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R10PhaseScan
import DGamma.L2R18NativePassage
import DGamma.L2R26WordBirth
import DGamma.L2R74QuietExtension
import DGamma.L2R83QuietAtExtendedPrefix
import DGamma.L2R83PassagePhaseScan

%default total
%unbound_implicits off

||| Use a common earlier quiet cut for an actual passage whose shared
||| prefix extends it by a specified literal lead. The passage supplies
||| both exact longer splits and still has to cross a non-root-birth edge.
export
0 passagePhaseFromShortQuiet : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, start, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (passage : NativeRootPassage name key world error value old new) ->
  (short : Transitions first start) -> (lead : Transitions start (passageSource passage)) ->
  (0 prefixExact : appendTransitions short lead = passagePrefix passage) ->
  (leftQuiet : QuietExtension ne ke short old) -> (rightQuiet : QuietExtension ne ke short new) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (0 skip : (root : name) -> (comp : Component key value world error) -> Not (passageCrossed passage = OInsert root Root comp)) ->
  (0 checked : phaseScanOk ne ke right = True) -> phaseScanOk ne ke left = True
passagePhaseFromShortQuiet {name} {key} {world} {error} {value} {ne} {ke} {first} passage short lead prefixExact
    leftQuiet rightQuiet left right skip checked = passagePhaseScan passage
  (focus (MoreTransitions (passageOldCross passage) (MoreTransitions (passageOldRoot passage) (passageOldTail passage)))
    (passageOldSplit passage) leftQuiet)
  (focus (MoreTransitions (passageNewRoot passage) (MoreTransitions (passageNewCross passage) (passageNewTail passage)))
    (passageNewSplit passage) rightQuiet)
  (nativeTrailOfChain (passagePrefix passage)) left right skip checked
  where
    0 focus : {last : SystemState name key value world error} -> {whole : Transitions first last} ->
      (tail : Transitions (passageSource passage) last) ->
      (0 split : appendTransitions (passagePrefix passage) tail = whole) ->
      QuietExtension ne ke short whole -> QuietExtension ne ke (passagePrefix passage) whole
    focus {whole} tail split quiet = replace {p = \prior => QuietExtension ne ke prior whole} prefixExact
      (quietAtExtendedPrefix short lead tail quiet (trans (cong (\prior => appendTransitions prior tail) prefixExact) split))
