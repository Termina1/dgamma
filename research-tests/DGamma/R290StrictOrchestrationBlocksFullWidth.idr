module DGamma.R290StrictOrchestrationBlocksFullWidth

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow
import DGamma.R279BodyOrchestrationAt
import DGamma.R279CoreOrchestrationCell
import DGamma.R279BundleOrchestrationCell
import DGamma.R285OriginalRoleHit
import DGamma.R285Sweep
import DGamma.R285SweepSites
import DGamma.R286InitialPending
import DGamma.R288OrchestrationBodyMember
import DGamma.R290FullWidthGivesStrictBody

%default total
%unbound_implicits off

||| An actual original child/root birth or Retire/Remove in the right
||| strict body obstructs full width. It need not be alleged to be the
||| first such obstruction; the row belongs to this exact right edge.
public export
0 r290StrictOrchestrationBlocksFullWidth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1, r0, r1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  S (locatedActionOrdinal (r285OriginalRoleHit role)) = transitionCount (traceBeforeBlock block) ->
  (run : R285Sweep role block (actorBlockTransitionCount block)
    (o19InitialCursor nameEq keyEq protocol source bundle unique) (r286InitialPending bundle unique role)) ->
  {rightCell : Transition r0 r1} -> R279BodyOrchestrationAt block rightCell ->
  Not (length (r285SweepSites run) = actorBlockTransitionCount block)
r290StrictOrchestrationBlocksFullWidth {name} {key} {world} {error} {value}
    bundle unique role block contact run {rightCell} obstruction complete =
  incompatible notLife (Builtin.fst (r290FullWidthGivesStrictBody bundle unique role block contact run complete
    rightCell (r288OrchestrationBodyMember obstruction)))
  where
    0 controlNotLife : {controlled : name} -> {action : Action name key value world error} ->
      O19LocalControl controlled action -> isLifecycleAction action = False
    controlNotLife LocalRetire = Refl
    controlNotLife LocalRemove = Refl

    0 notLife : isLifecycleAction (transitionAction rightCell) = False
    notLife = case orchestrationOrigin obstruction of
      Left (_, R279CoreChildBirth _ _ row) => cong isLifecycleAction (registrationRequest row)
      Left (_, R279CoreChildControl _ control row) =>
        trans (cong isLifecycleAction (controlRequest row)) (controlNotLife control)
      Right (_, R279BundleRootBirth _ _ _ row _) => cong isLifecycleAction (registrationRequest row)
      Right (_, R279BundleRootControl _ _ control _ row) =>
        trans (cong isLifecycleAction (controlRequest row)) (controlNotLife control)

    0 incompatible : isLifecycleAction (transitionAction rightCell) = False -> PaperActivationStep rightCell -> Void
    incompatible no (PaperBeginStep action _) = uninhabited (trans (sym no) (cong isLifecycleAction action))
    incompatible no (PaperIterStep action _) = uninhabited (trans (sym no) (cong isLifecycleAction action))
    incompatible no (PaperFinishStep action _) = uninhabited (trans (sym no) (cong isLifecycleAction action))
