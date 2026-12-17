module DGamma.L2R28Placement

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3Attached
import DGamma.L2R3AttachedGap
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R7PlacedCoverage
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R21GroupTerminal
import DGamma.L2R26WordBirth
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R28InternalSchedules
import DGamma.L2R28InternalObservations
import DGamma.L2R28ReleaseEpisode
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| This is the two-entry fiber of anchor 10 in the full three-entry
||| catalog. It is not a claim that the earlier Root0 was absent.
export
0 regroupedPlacedCatalog : placedRootsAt (fst fixtureDictionaries) (snd fixtureDictionaries) (controlScheduleTrail True) 10 =
  [MkRootCatalogEntry 10 4 (anchorComponent True), MkRootCatalogEntry 11 5 (anchorComponent False)]
regroupedPlacedCatalog = trans (cong (filter sameGroup) (fst regroupedProfile))
  (observed (fst (consInjective anchors)) (fst (consInjective (snd (consInjective anchors))))
    (fst (consInjective (snd (consInjective (snd (consInjective anchors)))))))
  where
    sameGroup : RootCatalogEntry Nat Bool Unit String (\key => Unit) -> Bool
    sameGroup entry = anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (controlScheduleTrail True) (catalogOrdinal entry) == Just 10
    0 anchors : map (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (controlScheduleTrail True)) [0, 10, 11] =
      [Nothing, Just 10, Just 10]
    anchors = fst (snd regroupedProfile)
    0 filterHead : {a : Type} -> (test : a -> Bool) -> (entry : a) -> (rest : List a) ->
      (seen : Bool) -> (0 eq : test entry = seen) ->
      filter test (entry :: rest) = (if seen then entry :: filter test rest else filter test rest)
    filterHead test entry rest False eq = rewrite eq in Refl
    filterHead test entry rest True eq = rewrite eq in Refl
    0 observed :
      (0 at0 : anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (controlScheduleTrail True) 0 = Nothing) ->
      (0 at4 : anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (controlScheduleTrail True) 10 = Just 10) ->
      (0 at5 : anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (controlScheduleTrail True) 11 = Just 10) ->
      filter sameGroup [MkRootCatalogEntry 0 0 registeredParent, MkRootCatalogEntry 10 4 (anchorComponent True),
        MkRootCatalogEntry 11 5 (anchorComponent False)] =
        [MkRootCatalogEntry 10 4 (anchorComponent True), MkRootCatalogEntry 11 5 (anchorComponent False)]
    observed at0 at4 at5 = trans (filterHead sameGroup (MkRootCatalogEntry 0 0 registeredParent)
      [MkRootCatalogEntry 10 4 (anchorComponent True), MkRootCatalogEntry 11 5 (anchorComponent False)] False
      (cong (\n => n == Just 10) at0))
      (trans (filterHead sameGroup (MkRootCatalogEntry 10 4 (anchorComponent True))
        [MkRootCatalogEntry 11 5 (anchorComponent False)] True (cong (\n => n == Just 10) at4))
        (cong (MkRootCatalogEntry 10 4 (anchorComponent True) ::)
          (filterHead sameGroup (MkRootCatalogEntry 11 5 (anchorComponent False)) [] True (cong (\n => n == Just 10) at5))))

||| The first physically located member of the native episode's tail.
public export
0 regroupedRepresentative : DGamma.L2R3AttachedGap.AttachedBundleOccurrence Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) (controlScheduleRun True) (OInsert 4 Root (anchorComponent True)) 10
regroupedRepresentative = pairedEpisodeMember {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
  {nameEq = fst fixtureDictionaries} {keyEq = snd fixtureDictionaries} {actor = 0} {seed = 4} {later = 5}
  {firstComp = anchorComponent True} {nextComp = anchorComponent False}
  {initial = registeredState 0} {boundary = controlScheduleState True 3}
  {afterFirst = controlScheduleState True 4} {afterSecond = controlScheduleState True 5}
  {last = controlScheduleState True 5} regroupedReleaseEpisode Refl Refl NoTransitions NoLifecycleByEnd Refl

||| The complete two-root native tail of the actual B-then-A schedule,
||| attached immediately following the observed final A release. Root4 is
||| the key witness; Root5 may use the earlier-forced-root reason.
public export
0 regroupedPlaced : PlacedBundle Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
  (snd fixtureDictionaries) (controlScheduleTrail True) 10
regroupedPlaced = MkPlacedBundle (OInsert 4 Root (anchorComponent True)) 10 member
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep (controlScheduleState True 3) (controlScheduleEdge True 3) _
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep (controlScheduleState True 4) (controlScheduleEdge True 4) _
      (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd (controlScheduleState True 5))))
  Refl (sym regroupedPlacedCatalog)
  where
    0 births : Transitions (controlScheduleState True 3) (controlScheduleState True 5)
    births = MoreTransitions (controlScheduleEdge True 3) (MoreTransitions (controlScheduleEdge True 4) NoTransitions)
    0 ordered : DGamma.L2R3Attached.OrderedForcedRootBundle (fst fixtureDictionaries) 0 (releaseCore regroupedReleaseEpisode) [] births
    ordered = DGamma.L2R3Attached.ForcedBundleStep 4 (anchorComponent True) (controlScheduleEdge True 3)
      (MoreTransitions (controlScheduleEdge True 4) NoTransitions) Refl
      (DGamma.L2R3Attached.KeyReleased (episodeLocalRelease regroupedReleaseEpisode))
      (DGamma.L2R3Attached.ForcedBundleStep 5 (anchorComponent False) (controlScheduleEdge True 4) NoTransitions Refl
        (DGamma.L2R3Attached.EarlierForcedRoot {earlier = 4} Here) DGamma.L2R3Attached.ForcedBundleEnd)
    0 installed : InstalledTrace Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 births
    installed = InstalledStep (registeredAction 10) OInsertTag Refl (MoreTransitions (controlScheduleEdge True 4) NoTransitions) Refl
      (InstalledStep (registeredAction 11) OInsertTag Refl NoTransitions Refl (InstalledEnd Refl))
    0 block : LocatedOpenEpisodeBlockAttached Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      0 (controlScheduleRun True)
    block = attachBirthBody regroupedReleaseEpisode births NoTransitions ordered installed NoLifecycleByEnd Refl
    0 member : DGamma.L2R3AttachedGap.AttachedBundleOccurrence Nat Bool Unit String (\key => Unit)
      (fst fixtureDictionaries) (snd fixtureDictionaries) (controlScheduleRun True) (OInsert 4 Root (anchorComponent True)) 10
    member = DGamma.L2R3AttachedGap.MkAttachedBundleOccurrence 0 block (controlScheduleState True 3)
      (releaseCore regroupedReleaseEpisode) (episodeOwnedCore regroupedReleaseEpisode) births ordered Refl
      (MkLocatedActionOccurrence (controlScheduleState True 3) (controlScheduleState True 4) NoTransitions
        (controlScheduleEdge True 3) (MoreTransitions (controlScheduleEdge True 4) NoTransitions) Refl Refl)
      10 Refl Refl reflexive (LTESucc (lteSuccRight reflexive))

||| Both members—including the independently decoded second birth—are
||| placed on exactly this native trail in the frozen production grammar.
export
0 regroupedProductionMembers :
  (DGamma.CP3.AttachedBundleOccurrence Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (controlScheduleRun True) (OInsert 4 Root (anchorComponent True)) 10,
   DGamma.CP3.AttachedBundleOccurrence Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (controlScheduleRun True) (OInsert 5 Root (anchorComponent False)) 11)
regroupedProductionMembers =
  (productionBundleMember (placedCatalogCoverage regroupedPlaced (MkRootCatalogEntry 10 4 (anchorComponent True))
    (replace {p = Elem (MkRootCatalogEntry 10 4 (anchorComponent True))} (sym regroupedPlacedCatalog) Here)),
   productionBundleMember (placedCatalogCoverage regroupedPlaced (MkRootCatalogEntry 11 5 (anchorComponent False))
    (replace {p = Elem (MkRootCatalogEntry 11 5 (anchorComponent False))} (sym regroupedPlacedCatalog) (There Here))))
