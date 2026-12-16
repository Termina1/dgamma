module DGamma.L2R30ReachedPhases

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R27Native
import DGamma.L2R27License
import DGamma.L2R6Iteration
import DGamma.L2R27Source
import DGamma.L2R28InternalSchedules
import DGamma.L2R30ReachedBA
import DGamma.L2R29LinkedSiblingRun
import Prelude.EqOrd
import Prelude.Interfaces
import DGamma.L2R3AttachedGap
import DGamma.L2R3Attached
import DGamma.L2R21Grammar
import DGamma.L2R21Episode
import DGamma.L2R7PlacedCoverage
import DGamma.L2R21GroupTerminal
import DGamma.L2R28InternalObservations
import DGamma.L2R18NativePassage
import DGamma.L2R19PrefixPhases
import DGamma.L2R10PhaseScan
import DGamma.L2R9OrdinalScan
import DGamma.L2R8NativeWords
import DGamma.L2R20RetireScans
import DGamma.L2R6FrontNormal
import DGamma.L2R6Anchors
import DGamma.L2R5RootCatalog
import DGamma.L2R3ForcedClosure
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorNative
import DGamma.L2R19PrefixFixtures
import DGamma.L2R11WordInventory
import Data.Bool
import Data.DPair
import Data.List.Quantifiers
import Decidable.Decidable
import Decidable.Equality.Core
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect the actual reached trace, with neither root target fixed in advance.
public export
0 baTrail : {middle, final : SystemState Nat Bool (\k => Unit) Unit String} ->
  (0 early : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 2) (baCut 0) = Just (ORemoveTag, baCut 1)) ->
  (0 late : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 1) (baCut 1) = Just (ORemoveTag, baCut 2)) ->
  (0 birth4 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 4 Root (anchorComponent True)) (baCut 2) = Just (OInsertTag, middle)) ->
  (0 birth5 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 5 Root (anchorComponent False)) middle = Just (OInsertTag, final)) ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\k => Unit) (baRun early late birth4 birth5)
baTrail early late birth4 birth5 = nativeTrailOfChain (baRun early late birth4 birth5)

||| The bounded native stem already contains both actual release hits and
||| exactly one prior root. The root suffix will not add releases.
export
0 baStemScans :
  (0 early : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 2) (baCut 0) = Just (ORemoveTag, baCut 1)) ->
  (0 late : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 1) (baCut 1) = Just (ORemoveTag, baCut 2)) ->
  (scanRootCatalog 0 (nativeTrailOfChain (baStem early late)) = [MkRootCatalogEntry 0 0 registeredParent],
   scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent True) 0 10 (nativeTrailOfChain (baStem early late)) = [9],
   scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 0 11 (nativeTrailOfChain (baStem early late)) = [8],
   transitionCount (baStem early late) = 10)
baStemScans early late = (Refl, Refl, Refl, Refl)

||| The two root births at the actual replayed states, in external order.
public export
0 baBirthTail : {middle, final : SystemState Nat Bool (\k => Unit) Unit String} ->
  (0 birth4 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 4 Root (anchorComponent True)) (baCut 2) = Just (OInsertTag, middle)) ->
  (0 birth5 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 5 Root (anchorComponent False)) middle = Just (OInsertTag, final)) ->
  Transitions (baCut 2) final
baBirthTail birth4 birth5 =
  MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True)) OInsertTag birth4)
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (anchorComponent False)) OInsertTag birth5) NoTransitions)

||| Compose the checked availability views at the producer's actual release
||| cut. This value is indexed by the same native run, not by an old route.
public export
0 baStitchedTrail : {middle, final : SystemState Nat Bool (\k => Unit) Unit String} ->
  (0 early : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 2) (baCut 0) = Just (ORemoveTag, baCut 1)) ->
  (0 late : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 1) (baCut 1) = Just (ORemoveTag, baCut 2)) ->
  (0 birth4 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 4 Root (anchorComponent True)) (baCut 2) = Just (OInsertTag, middle)) ->
  (0 birth5 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 5 Root (anchorComponent False)) middle = Just (OInsertTag, final)) ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\k => Unit) (baRun early late birth4 birth5)
baStitchedTrail early late birth4 birth5 = appendAvailability (nativeTrailOfChain (baStem early late))
  (nativeTrailOfChain (baBirthTail birth4 birth5))

||| At the stitched native cut: actual nonempty group, including the later
||| root whose own distinct release is earlier than the shared maximum.
export
0 baAnchorGroup : {middle, final : SystemState Nat Bool (\k => Unit) Unit String} ->
  (0 early : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 2) (baCut 0) = Just (ORemoveTag, baCut 1)) ->
  (0 late : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 1) (baCut 1) = Just (ORemoveTag, baCut 2)) ->
  (0 birth4 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 4 Root (anchorComponent True)) (baCut 2) = Just (OInsertTag, middle)) ->
  (0 birth5 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 5 Root (anchorComponent False)) middle = Just (OInsertTag, final)) ->
  placedRootsAt (fst fixtureDictionaries) (snd fixtureDictionaries) (baStitchedTrail early late birth4 birth5) 10 =
    [MkRootCatalogEntry 10 4 (anchorComponent True), MkRootCatalogEntry 11 5 (anchorComponent False)]
baAnchorGroup early late birth4 birth5 = Refl

||| Derive genuine intervals for the exact reached trace from just its
||| physical post-crossing stem; the root portion supplies no ownership.
export
0 baTerminalPhaseFamily : {middle, final : SystemState Nat Bool (\k => Unit) Unit String} ->
  (0 early : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 2) (baCut 0) = Just (ORemoveTag, baCut 1)) ->
  (0 late : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 1) (baCut 1) = Just (ORemoveTag, baCut 2)) ->
  (0 birth4 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 4 Root (anchorComponent True)) (baCut 2) = Just (OInsertTag, middle)) ->
  (0 birth5 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 5 Root (anchorComponent False)) middle = Just (OInsertTag, final)) ->
  (entry : RootCatalogEntry Nat Bool Unit String (\k => Unit)) ->
  (0 member : Elem entry (scanRootCatalog 0 (baStitchedTrail early late birth4 birth5))) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (baStitchedTrail early late birth4 birth5) (catalogOrdinal entry)) ->
  ForcedRootPhase Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (baStitchedTrail early late birth4 birth5) entry
baTerminalPhaseFamily early late birth4 birth5 = prefixTestsProduceForcedFamily (fst fixtureDictionaries) (snd fixtureDictionaries)
  (nativeTrailOfChain (baStem early late)) (baStitchedTrail early late birth4 birth5) (baBirthTail birth4 birth5) Refl Refl

||| Exercise both actual phases. The first is a key seed; the second is
||| forced by order from the first and inherits that later physical release.
export
0 baBothPhases : {middle, final : SystemState Nat Bool (\k => Unit) Unit String} ->
  (0 early : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 2) (baCut 0) = Just (ORemoveTag, baCut 1)) ->
  (0 late : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 1) (baCut 1) = Just (ORemoveTag, baCut 2)) ->
  (0 birth4 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 4 Root (anchorComponent True)) (baCut 2) = Just (OInsertTag, middle)) ->
  (0 birth5 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 5 Root (anchorComponent False)) middle = Just (OInsertTag, final)) ->
  (ForcedRootPhase Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (baStitchedTrail early late birth4 birth5)
    (MkRootCatalogEntry 10 4 (anchorComponent True)),
   ForcedRootPhase Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (baStitchedTrail early late birth4 birth5)
    (MkRootCatalogEntry 11 5 (anchorComponent False)))
baBothPhases early late birth4 birth5 =
  (baTerminalPhaseFamily early late birth4 birth5 (MkRootCatalogEntry 10 4 (anchorComponent True))
    (There Here) (KeyForces {ordinal = 10} (There Here) Refl),
   baTerminalPhaseFamily early late birth4 birth5 (MkRootCatalogEntry 11 5 (anchorComponent False))
    (There (There Here)) (OrderForces {earlier = 10} {later = 11}
      (KeyForces {ordinal = 10} (There Here) Refl) (There (There Here)) reflexive))

||| Both maxima are the *same* exact cut, and each placement target is its
||| physical ordered rank. Root0 stays unforced and outside the group.
export
0 baPhysicalTargets : {middle, final : SystemState Nat Bool (\k => Unit) Unit String} ->
  (0 early : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 2) (baCut 0) = Just (ORemoveTag, baCut 1)) ->
  (0 late : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 1) (baCut 1) = Just (ORemoveTag, baCut 2)) ->
  (0 birth4 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 4 Root (anchorComponent True)) (baCut 2) = Just (OInsertTag, middle)) ->
  (0 birth5 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 5 Root (anchorComponent False)) middle = Just (OInsertTag, final)) ->
  (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (baStitchedTrail early late birth4 birth5) 0 = Nothing,
   anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (baStitchedTrail early late birth4 birth5) 10 = Just 10,
   anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (baStitchedTrail early late birth4 birth5) 11 = Just 10,
   targetPosition (fst fixtureDictionaries) (snd fixtureDictionaries) (baStitchedTrail early late birth4 birth5) 10 = 10,
   targetPosition (fst fixtureDictionaries) (snd fixtureDictionaries) (baStitchedTrail early late birth4 birth5) 11 = 11)
baPhysicalTargets early late birth4 birth5 = (Refl, Refl, Refl, Refl, Refl)

||| A physical representative of the exact native root tail. Its first
||| reason uses the actual last A release; the next reason uses Root4
||| already consumed locally. Actual owner activity is a separate proof.
public export
0 baRepresentative : {middle, final : SystemState Nat Bool (\k => Unit) Unit String} ->
  (0 early : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 2) (baCut 0) = Just (ORemoveTag, baCut 1)) ->
  (0 late : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 1) (baCut 1) = Just (ORemoveTag, baCut 2)) ->
  (0 birth4 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 4 Root (anchorComponent True)) (baCut 2) = Just (OInsertTag, middle)) ->
  (0 birth5 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 5 Root (anchorComponent False)) middle = Just (OInsertTag, final)) ->
  (0 active : supportedActiveAt @{fst fixtureDictionaries} 0 final = True) ->
  DGamma.L2R3AttachedGap.AttachedBundleOccurrence Nat Bool Unit String (\k => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) (baRun early late birth4 birth5) (OInsert 4 Root (anchorComponent True)) 10
baRepresentative {middle} {final} early late birth4 birth5 active =
  DGamma.L2R3AttachedGap.MkAttachedBundleOccurrence 0
    (attachBirthBody (baEpisode early late) (baBirthTail birth4 birth5) NoTransitions ordered installed NoLifecycleByEnd active)
    (baCut 2) (releaseCore (baEpisode early late)) (episodeOwnedCore (baEpisode early late))
    (baBirthTail birth4 birth5) ordered Refl
    (MkLocatedActionOccurrence (baCut 2) middle NoTransitions f4 (MoreTransitions f5 NoTransitions) Refl Refl)
    10 Refl Refl reflexive (LTESucc (lteSuccRight reflexive))
  where
    0 f4 : Transition (baCut 2) middle
    f4 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True)) OInsertTag birth4
    0 f5 : Transition middle final
    f5 = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (anchorComponent False)) OInsertTag birth5
    0 ordered : DGamma.L2R3Attached.OrderedForcedRootBundle (fst fixtureDictionaries) 0 (releaseCore (baEpisode early late)) [] (baBirthTail birth4 birth5)
    ordered = DGamma.L2R3Attached.ForcedBundleStep 4 (anchorComponent True) f4 (MoreTransitions f5 NoTransitions) Refl
      (DGamma.L2R3Attached.KeyReleased (episodeLocalRelease (baEpisode early late)))
      (DGamma.L2R3Attached.ForcedBundleStep 5 (anchorComponent False) f5 NoTransitions Refl
        (DGamma.L2R3Attached.EarlierForcedRoot {earlier = 4} Here) DGamma.L2R3Attached.ForcedBundleEnd)
    0 installed : InstalledTrace Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (baBirthTail birth4 birth5)
    installed = InstalledStep (OInsert 4 Root (anchorComponent True)) OInsertTag birth4 (MoreTransitions f5 NoTransitions) Refl
      (InstalledStep (OInsert 5 Root (anchorComponent False)) OInsertTag birth5 NoTransitions active4
        (InstalledEnd (installedAfterNonLife (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (OInsert 5 Root (anchorComponent False)) OInsertTag middle final Refl birth5 active4)))
      where
        0 active4 : installedAt @{fst fixtureDictionaries} 0 middle = True
        active4 = installedAfterNonLife (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (OInsert 4 Root (anchorComponent True)) OInsertTag (baCut 2) middle Refl birth4 Refl

||| Complete same-anchor catalog equality on this representative's native
||| root bundle, not just a scalar distance or a lone early birth.
export
0 baPlaced : {middle, final : SystemState Nat Bool (\k => Unit) Unit String} ->
  (0 early : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 2) (baCut 0) = Just (ORemoveTag, baCut 1)) ->
  (0 late : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 1) (baCut 1) = Just (ORemoveTag, baCut 2)) ->
  (0 birth4 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 4 Root (anchorComponent True)) (baCut 2) = Just (OInsertTag, middle)) ->
  (0 birth5 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 5 Root (anchorComponent False)) middle = Just (OInsertTag, final)) ->
  (0 active : supportedActiveAt @{fst fixtureDictionaries} 0 final = True) ->
  PlacedBundle Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (baStitchedTrail early late birth4 birth5) 10
baPlaced early late birth4 birth5 active = MkPlacedBundle (OInsert 4 Root (anchorComponent True)) 10
  (baRepresentative early late birth4 birth5 active) (nativeTrailOfChain (baBirthTail birth4 birth5)) Refl
  (sym (baAnchorGroup early late birth4 birth5))

||| Decode each actual physical position into the frozen CP3 grammar. Root5
||| is obtained from the complete catalog, not by using Root4's position.
export
0 baProductionCoverage : {middle, final : SystemState Nat Bool (\k => Unit) Unit String} ->
  (0 early : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 2) (baCut 0) = Just (ORemoveTag, baCut 1)) ->
  (0 late : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 1) (baCut 1) = Just (ORemoveTag, baCut 2)) ->
  (0 birth4 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 4 Root (anchorComponent True)) (baCut 2) = Just (OInsertTag, middle)) ->
  (0 birth5 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 5 Root (anchorComponent False)) middle = Just (OInsertTag, final)) ->
  (0 active : supportedActiveAt @{fst fixtureDictionaries} 0 final = True) ->
  (DGamma.CP3.AttachedBundleOccurrence Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (baRun early late birth4 birth5) (OInsert 4 Root (anchorComponent True)) 10,
   DGamma.CP3.AttachedBundleOccurrence Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (baRun early late birth4 birth5) (OInsert 5 Root (anchorComponent False)) 11)
baProductionCoverage early late birth4 birth5 active =
  (productionBundleMember (placedCatalogCoverage (baPlaced early late birth4 birth5 active) (MkRootCatalogEntry 10 4 (anchorComponent True))
    (replace {p = Elem (MkRootCatalogEntry 10 4 (anchorComponent True))} (sym (baAnchorGroup early late birth4 birth5)) Here)),
   productionBundleMember (placedCatalogCoverage (baPlaced early late birth4 birth5 active) (MkRootCatalogEntry 11 5 (anchorComponent False))
    (replace {p = Elem (MkRootCatalogEntry 11 5 (anchorComponent False))} (sym (baAnchorGroup early late birth4 birth5)) (There Here))))
