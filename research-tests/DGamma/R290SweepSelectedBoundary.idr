module DGamma.R290SweepSelectedBoundary

import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R236NativeTape
import DGamma.R236ReselectionGeometry
import DGamma.R279BodyOrchestrationAt
import DGamma.R279CoreOrchestrationCell
import DGamma.R279BundleOrchestrationCell
import DGamma.R279InstalledNoOwnBegin
import DGamma.R279OriginalBodyOwnedPaper
import DGamma.R279OwnedPaperAdvance
import DGamma.R285OriginalRoleHit
import DGamma.R285Sweep
import DGamma.R286InitialPending
import DGamma.R286SweepOriginalRole
import DGamma.R287RoleControlAt
import DGamma.R289FullWidthOrFirstOrchestration
import DGamma.R290ChooseLastMember
import DGamma.R290ContactDisposition
import DGamma.R290MemberPosition
import DGamma.R290NativeRoleAt
import DGamma.R290ReadMeasuredOrchestration
import DGamma.R290ReadNativeRole

%default total
%unbound_implicits off

||| Produce the terminal strict incidence on the selected left spine.
||| At a native orchestration, its role's own lift has the measured
||| coordinate, so the real R286 original-role contact test cannot take
||| its apart arm. Keep its actual run; only native control calls C03.
public export
0 r290SweepSelectedBoundary :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  Either (transitionCount (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) = Z)
    (before : SystemState name key value world error **
     edge : Transition before (blockEnd (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) **
     member : OccursIn edge (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) **
     (S (r290MemberPosition member) = transitionCount (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))),
      S (transitionCount (prefixToBlockOpening (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) + r290MemberPosition member) =
        transitionCount (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))),
      Either
        (O19OwnedPaperLabel (actorLeft swap) (transitionAction edge) (transitionTag edge),
         (transitionAction edge = LAdvance (actorLeft swap), Either (transitionTag edge = LIterTag) (transitionTag edge = LFinishTag)))
        (role : R279BodyOrchestrationAt (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) edge **
         (locatedActionOrdinal (r285OriginalRoleHit role) =
           transitionCount (prefixToBlockOpening (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) + r290MemberPosition member,
          (contact : S (locatedActionOrdinal (r285OriginalRoleHit role)) =
             transitionCount (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) **
           run : R285Sweep role (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
             (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
             (o19InitialCursor nameEq keyEq protocol source bundle unique) (r286InitialPending bundle unique role) **
           native : R290NativeRoleAt (orchestrationOrigin role) **
           R290ContactDisposition bundle unique role (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) contact run native)))))
r290SweepSelectedBoundary {name} {key} {world} {error} {value}
    nameEq keyEq protocol swap source blocks bundle safety unique =
  case r290ChooseLastMember (blockBody leftBlock) of
    Left empty => Left empty
    Right (before ** edge ** member ** terminal) =>
      Right (before ** edge ** member ** (terminal, touch edge member terminal,
        classify edge member (touch edge member terminal) (isLifecycleAction (transitionAction edge)) Refl))
  where
    0 leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source
    leftBlock = decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)

    0 rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source
    rightBlock = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)

    0 touch : {before : SystemState name key value world error} -> (edge : Transition before (blockEnd leftBlock)) ->
      (member : OccursIn edge (blockBody leftBlock)) -> S (r290MemberPosition member) = transitionCount (blockBody leftBlock) ->
      S (transitionCount (prefixToBlockOpening leftBlock) + r290MemberPosition member) = transitionCount (traceBeforeBlock rightBlock)
    touch edge member terminal =
      trans (plusSuccRightSucc (transitionCount (prefixToBlockOpening leftBlock)) (r290MemberPosition member))
        (trans (cong (transitionCount (prefixToBlockOpening leftBlock) +) terminal)
          (trans (sym (r236NativeAppendCount (prefixToBlockOpening leftBlock) (blockBody leftBlock)))
            (sym (trans (r236OrderCutCount leftBlock rightBlock (safetyBlocksOrdered safety))
              (trans (cong (transitionCount (prefixThroughBlock leftBlock) +) (safetyBlocksAdjacent safety))
                (plusZeroRightNeutral (transitionCount (prefixThroughBlock leftBlock))))))))

    0 fill : {before : SystemState name key value world error} -> {edge : Transition before (blockEnd leftBlock)} ->
      (role : R279BodyOrchestrationAt leftBlock edge) ->
      (0 at : S (locatedActionOrdinal (r285OriginalRoleHit role)) = transitionCount (traceBeforeBlock rightBlock)) ->
      (run : R285Sweep role rightBlock (actorBlockTransitionCount rightBlock)
        (o19InitialCursor nameEq keyEq protocol source bundle unique) (r286InitialPending bundle unique role)) ->
      R290NativeRoleAt (orchestrationOrigin role) ->
      (native : R290NativeRoleAt (orchestrationOrigin role) ** R290ContactDisposition bundle unique role rightBlock at run native)
    fill (MkR279BodyOrchestrationAt _ _ _ _ _ _ _) _ _ (R290CoreBirthAt inCore child component row) =
      (R290CoreBirthAt inCore child component row ** ())
    fill (MkR279BodyOrchestrationAt _ _ _ _ _ _ _) _ _ (R290AttachedBirthAt inBundle prior root component row reason) =
      (R290AttachedBirthAt inBundle prior root component row reason ** ())
    fill role@(MkR279BodyOrchestrationAt _ _ _ _ _ _ (Left (_, R279CoreChildControl _ _ _))) at run
        native@(R290ControlAt _ _ control row authentic) =
      (native ** r289FullWidthOrFirstOrchestration bundle unique role rightBlock at run control row authentic)
    fill role@(MkR279BodyOrchestrationAt _ _ _ _ _ _ (Right (_, R279BundleRootControl _ _ _ _ _))) at run
        native@(R290ControlAt _ _ control row authentic) =
      (native ** r289FullWidthOrFirstOrchestration bundle unique role rightBlock at run control row authentic)

    0 classify : {before : SystemState name key value world error} -> (edge : Transition before (blockEnd leftBlock)) ->
      (member : OccursIn edge (blockBody leftBlock)) ->
      S (transitionCount (prefixToBlockOpening leftBlock) + r290MemberPosition member) = transitionCount (traceBeforeBlock rightBlock) ->
      (life : Bool) -> isLifecycleAction (transitionAction edge) = life ->
      Either
        (O19OwnedPaperLabel (actorLeft swap) (transitionAction edge) (transitionTag edge),
         (transitionAction edge = LAdvance (actorLeft swap), Either (transitionTag edge = LIterTag) (transitionTag edge = LFinishTag)))
        (role : R279BodyOrchestrationAt leftBlock edge **
          (locatedActionOrdinal (r285OriginalRoleHit role) = transitionCount (prefixToBlockOpening leftBlock) + r290MemberPosition member,
           (contact : S (locatedActionOrdinal (r285OriginalRoleHit role)) = transitionCount (traceBeforeBlock rightBlock) **
            run : R285Sweep role rightBlock (actorBlockTransitionCount rightBlock)
              (o19InitialCursor nameEq keyEq protocol source bundle unique) (r286InitialPending bundle unique role) **
            native : R290NativeRoleAt (orchestrationOrigin role) **
            R290ContactDisposition bundle unique role rightBlock contact run native)))
    classify edge member _ True exact = keep
      (r279OriginalBodyOwnedPaper nameEq keyEq (actorLeft swap) (actorRight swap) source leftBlock (replayAligned bundle) edge member exact)
      where
        0 keep : {result : Type} -> O19OwnedPaperLabel (actorLeft swap) (transitionAction edge) (transitionTag edge) ->
          Either
            (O19OwnedPaperLabel (actorLeft swap) (transitionAction edge) (transitionTag edge),
             (transitionAction edge = LAdvance (actorLeft swap), Either (transitionTag edge = LIterTag) (transitionTag edge = LFinishTag)))
            result
        keep paper = Left (paper, r279OwnedPaperAdvance paper
          (r279InstalledNoOwnBegin nameEq keyEq (actorLeft swap) (blockBodyInstalled leftBlock) member))
    classify edge member contact False exact =
      case r290ReadMeasuredOrchestration nameEq keyEq (actorLeft swap) leftBlock (replayAligned bundle) edge member exact of
        (role ** at) => case r286SweepOriginalRole bundle unique role rightBlock of
          Left apart => void (apart (trans (cong S at) contact))
          Right (observed, run) => Right (role ** (at, (observed ** run ** fill role observed run (r290ReadNativeRole role))))
