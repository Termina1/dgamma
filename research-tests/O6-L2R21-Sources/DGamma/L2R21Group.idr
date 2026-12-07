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

||| Scan a literal suffix of two retire runs around one root. It always has
||| one birth and no ORemove, even for an unrelated component's release scan.
export
0 retireTailScans : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
  {component : Component key value world error} -> {n, m : Nat} ->
  {first, beforeRoot, afterRoot, last : SystemState name key value world error} ->
  {past : Transitions first beforeRoot} -> {post : Transitions afterRoot last} ->
  (observing : Component key value world error) -> (offset, bound : Nat) ->
  (before : RetireSpine nameEq keyEq root owner n past) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) beforeRoot = Just (OInsertTag, afterRoot)) ->
  (after : RetireSpine nameEq keyEq root owner m post) ->
  (scanRootCatalog offset (retireRootSchedule {nameEq} {keyEq} {root} {owner} {component}
      (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd first) before checked after) =
      [MkRootCatalogEntry (transitionCount past + offset) root component],
   scanReleaseOrdinals nameEq keyEq observing offset bound (retireRootSchedule {nameEq} {keyEq} {root} {owner} {component}
      (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd first) before checked after) = [])
retireTailScans {name} {key} {world} {error} {value} {nameEq} {keyEq} {root} {owner} {component} {beforeRoot} {past} {post}
  observing offset bound before checked after =
  (trans (fst scanned) (rewrite fst (snd pastFacts) in rewrite fst (snd postFacts) in Refl),
   trans (snd scanned) (rewrite snd (snd pastFacts) in
     rewrite andFalseFalse ((transitionCount past + offset) < bound) in snd (snd postFacts)))
  where
    0 edge : Transition beforeRoot afterRoot
    edge = Fired nameEq keyEq (OInsert root Root component) OInsertTag checked
    0 suffix : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (MoreTransitions edge post)
    suffix = DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep beforeRoot edge post (retireSpineTrail after)
    0 scanned : (scanRootCatalog offset (appendAvailability (retireSpineTrail before) suffix) =
      scanRootCatalog offset (retireSpineTrail before) ++ scanRootCatalog (transitionCount past + offset) suffix,
      scanReleaseOrdinals nameEq keyEq observing offset bound (appendAvailability (retireSpineTrail before) suffix) =
      scanReleaseOrdinals nameEq keyEq observing offset bound (retireSpineTrail before) ++
        scanReleaseOrdinals nameEq keyEq observing (transitionCount past + offset) bound suffix)
    scanned = retireNativeScanAppend nameEq keyEq observing offset bound (retireSpineTrail before) suffix
    0 pastFacts : (transitionCount past = n, scanRootCatalog offset (retireSpineTrail before) = [],
      scanReleaseOrdinals nameEq keyEq observing offset bound (retireSpineTrail before) = [])
    pastFacts = retireSpineScans nameEq keyEq observing offset bound before
    0 postFacts : (transitionCount post = m, scanRootCatalog (S (transitionCount past + offset)) (retireSpineTrail after) = [],
      scanReleaseOrdinals nameEq keyEq observing (S (transitionCount past + offset)) bound (retireSpineTrail after) = [])
    postFacts = retireSpineScans nameEq keyEq observing (S (transitionCount past + offset)) bound after
