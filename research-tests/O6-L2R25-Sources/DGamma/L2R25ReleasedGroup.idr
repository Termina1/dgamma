module DGamma.L2R25ReleasedGroup

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5Extensional
import DGamma.L2R6Anchors
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireScans
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R8NativeWords
import DGamma.L2R25StableSchedule
import DGamma.L2R25StableMotion
import DGamma.L2R25StableCompact
import DGamma.L2R25StablePhase
import DGamma.L2R25StablePlacement
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| One compact output, complete native phases at EVERY cursor, composed
||| endpoint and actual production grammar plus full physical root coverage.
public export
record ReleasedGroupCompaction (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (actor, seed : name) (eligible : name -> Type) (seedComp : Component key value world error)
  {initial, boundary, first, oldEnd : SystemState name key value world error}
  (episode : ReleaseEpisode name key world error value ne ke actor seedComp initial boundary)
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (episodePrefixTrace episode))
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first))
  (n : Nat) {old : Transitions first oldEnd} (source : StableSchedule ne ke actor eligible base n old) where
  constructor MkReleasedGroupCompaction
  compactedGroup : StableCompaction name key world error value ne ke actor eligible base n source
  0 releasedPhasedPath : RetirePhasePath ne ke (stableMotionLength (compactMotion compactedGroup))
    (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck source)
    (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck (compactSchedule compactedGroup))
  0 releasedExternal : SameExternalOrchestration ne
    (appendTransitions (episodePrefixTrace episode) (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) old))
    (appendTransitions (episodePrefixTrace episode) (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) (compactTrace compactedGroup)))
  0 releasedEndpoint : RegistryExtensional name key world error value ne oldEnd (compactEnd compactedGroup)
  releasedPlacement : PlacedBundle name key world error value ne ke
    (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck (compactSchedule compactedGroup)) (transitionCount (episodePrefixTrace episode))
  0 releasedProductionMember : DGamma.CP3.AttachedBundleOccurrence name key world error value ne ke
    (appendTransitions (episodePrefixTrace episode) (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) (compactTrace compactedGroup)))
    (representativeAction releasedPlacement) (representativeOrdinal releasedPlacement)

||| The release seed is the actual checked insertion immediately after the
||| original release, and the original active endpoint is transported along
||| the produced native path. No desired target guards are admitted.
export
0 compactReleasedGroup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor, seed : name) -> {eligible : name -> Type} ->
  (seedComp : Component key value world error) ->
  {initial, boundary, first, oldEnd : SystemState name key value world error} -> {old : Transitions first oldEnd} ->
  (episode : ReleaseEpisode name key world error value ne ke actor seedComp initial boundary) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (episodePrefixTrace episode)) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke actor seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  (n : Nat) -> (source : StableSchedule ne ke actor eligible base n old) ->
  (0 originalActive : supportedActiveAt @{ne} actor oldEnd = True) ->
  ReleasedGroupCompaction name key world error value ne ke actor seed eligible seedComp episode base seedCheck n source
compactReleasedGroup {name} {key} {world} {error} {value} ne ke actor seed {eligible} seedComp {oldEnd} {old} episode base ready seedCheck n source originalActive =
  finish (compactStable ne ke n source)
  where
    0 finish : (result : StableCompaction name key world error value ne ke actor eligible base n source) ->
      ReleasedGroupCompaction name key world error value ne ke actor seed eligible seedComp episode base seedCheck n source
    finish result = case framedPathAgreement path of
      (external, endpoint) => certify external endpoint
      where
        0 path : RetirePhasePath ne ke (stableMotionLength (compactMotion result))
          (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck source)
          (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck (compactSchedule result))
        path = stableOnReleaseFrame {ne} {ke} {owner = actor} {seed} {seedComp} base ready seedCheck (compactMotion result)
        0 certify : (0 external : SameExternalOrchestration ne
            (appendTransitions (episodePrefixTrace episode) (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) old))
            (appendTransitions (episodePrefixTrace episode) (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) (compactTrace result)))) ->
          (0 endpoint : RegistryExtensional name key world error value ne oldEnd (compactEnd result)) ->
          ReleasedGroupCompaction name key world error value ne ke actor seed eligible seedComp episode base seedCheck n source
        certify external endpoint = certifyPlaced (placedStableOnCompact {ne} {ke} {actor} {seed} {seedComp} episode base ready seedCheck
          (compactSchedule result) (compactShape result) (trans (sym (activeByExtensional ne actor endpoint)) originalActive))
          where
            0 certifyPlaced : (placement : PlacedBundle name key world error value ne ke
              (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck (compactSchedule result)) (transitionCount (episodePrefixTrace episode))) ->
              ReleasedGroupCompaction name key world error value ne ke actor seed eligible seedComp episode base seedCheck n source
            certifyPlaced placement = MkReleasedGroupCompaction result path external endpoint placement (productionBundleMember (placedMember placement))
