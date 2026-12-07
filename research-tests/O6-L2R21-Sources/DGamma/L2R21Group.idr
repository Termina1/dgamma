module DGamma.L2R21Group

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import Prelude.EqOrd
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3Attached
import DGamma.L2R3AttachedGap
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R8NativeWords
import DGamma.L2R10PhaseScan
import DGamma.L2R18NativePassage
import DGamma.L2R19PrefixPhases
import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireNormalize
import DGamma.L2R21Episode
import Data.Bool
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Prefix at the completed release, first checked root, checked foreign
||| Retires, second checked root, more checked foreign Retires. The first
||| root never crosses the second. Both root components may declare keys.
public export
0 groupSchedule : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {seed, later, owner : name} ->
  {firstComp, nextComp : Component key value world error} -> {n, m : Nat} ->
  {initial, boundary, afterFirst, beforeSecond, afterSecond, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {past : Transitions afterFirst beforeSecond} -> {post : Transitions afterSecond last} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)) ->
  (before : RetireSpine nameEq keyEq later owner n past) ->
  (0 nextCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert later Root nextComp) beforeSecond = Just (OInsertTag, afterSecond)) ->
  (after : RetireSpine nameEq keyEq later owner m post) ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
    (appendTransitions pre (MoreTransitions (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck)
      (appendTransitions past (MoreTransitions (Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag nextCheck) post))))
groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} {boundary} {past} {post}
  base firstCheck before nextCheck after = appendAvailability base
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep boundary
      (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck)
      (appendTransitions past (MoreTransitions (Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag nextCheck) post))
      (retireRootSchedule {nameEq} {keyEq} {root = later} {owner} {component = nextComp}
        (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd _) before nextCheck after))
