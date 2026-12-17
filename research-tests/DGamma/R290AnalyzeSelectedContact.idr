module DGamma.R290AnalyzeSelectedContact

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R279BodyOrchestrationAt
import DGamma.R279CoreOrchestrationCell
import DGamma.R279BundleOrchestrationCell
import DGamma.R285OriginalRoleHit
import DGamma.R285Sweep
import DGamma.R286InitialPending
import DGamma.R286SweepSelectedContact
import DGamma.R287RoleControlAt
import DGamma.R289FullWidthOrFirstOrchestration
import DGamma.R290ContactDisposition
import DGamma.R290NativeRoleAt
import DGamma.R290ReadNativeRole

%default total
%unbound_implicits off

||| Follow the actual R286 selected observation. A lifecycle cell or an
||| apart orchestration yields no contact report. At contact, keep the
||| actual run and native role. Only authentic native controls are fed
||| into C03, with that very run and its original contact coordinate.
public export
0 r290AnalyzeSelectedContact :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (leftCell : Transition l0 l1) ->
  OccursIn leftCell (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) ->
  Either
    (O19OwnedPaperLabel (actorLeft swap) (transitionAction leftCell) (transitionTag leftCell),
     (transitionAction leftCell = LAdvance (actorLeft swap), Either (transitionTag leftCell = LIterTag) (transitionTag leftCell = LFinishTag)))
    (role : R279BodyOrchestrationAt (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) leftCell **
      Either
        (Not (S (locatedActionOrdinal (r285OriginalRoleHit role)) =
          transitionCount (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))),
         R290NativeRoleAt (orchestrationOrigin role))
        (contact : S (locatedActionOrdinal (r285OriginalRoleHit role)) =
            transitionCount (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) **
         run : R285Sweep role (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
           (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
           (o19InitialCursor nameEq keyEq protocol source bundle unique) (r286InitialPending bundle unique role) **
         native : R290NativeRoleAt (orchestrationOrigin role) **
         R290ContactDisposition bundle unique role (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) contact run native))
r290AnalyzeSelectedContact {name} {key} {world} {error} {value}
    nameEq keyEq protocol swap source blocks bundle safety unique leftCell member =
  case r286SweepSelectedContact nameEq keyEq protocol swap source blocks bundle safety unique leftCell member of
    Left activation => Left activation
    Right (role ** Left apart) => Right (role ** Left (apart, r290ReadNativeRole role))
    Right (role ** Right (contact, run)) => Right (role ** Right
      (contact ** run ** fill role contact run (r290ReadNativeRole role)))
  where
    0 rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source
    rightBlock = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)

    0 fill :
      (role : R279BodyOrchestrationAt (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) leftCell) ->
      (0 contact : S (locatedActionOrdinal (r285OriginalRoleHit role)) = transitionCount (traceBeforeBlock rightBlock)) ->
      (run : R285Sweep role rightBlock (actorBlockTransitionCount rightBlock)
        (o19InitialCursor nameEq keyEq protocol source bundle unique) (r286InitialPending bundle unique role)) ->
      (native : R290NativeRoleAt (orchestrationOrigin role)) ->
      (retained : R290NativeRoleAt (orchestrationOrigin role) ** R290ContactDisposition bundle unique role rightBlock contact run retained)
    fill (MkR279BodyOrchestrationAt _ _ _ _ _ _ _) _ _ (R290CoreBirthAt inCore child component row) =
      (R290CoreBirthAt inCore child component row ** ())
    fill (MkR279BodyOrchestrationAt _ _ _ _ _ _ _) _ _ (R290AttachedBirthAt inBundle prior root component row reason) =
      (R290AttachedBirthAt inBundle prior root component row reason ** ())
    fill role@(MkR279BodyOrchestrationAt _ _ _ _ _ _ (Left (_, R279CoreChildControl _ _ _))) contact run
        native@(R290ControlAt _ _ control row authentic) =
      (native ** r289FullWidthOrFirstOrchestration bundle unique role rightBlock contact run control row authentic)
    fill role@(MkR279BodyOrchestrationAt _ _ _ _ _ _ (Right (_, R279BundleRootControl _ _ _ _ _))) contact run
        native@(R290ControlAt _ _ control row authentic) =
      (native ** r289FullWidthOrFirstOrchestration bundle unique role rightBlock contact run control row authentic)
