module DGamma.R290FullWidthIffStrictBody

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
import DGamma.R279BodyOrchestrationAt
import DGamma.R285OriginalRoleHit
import DGamma.R285Sweep
import DGamma.R285SweepSites
import DGamma.R286InitialPending
import DGamma.R287RoleControlAt
import DGamma.R289FullWidthFromRoster
import DGamma.R290FullWidthGivesStrictBody

%default total
%unbound_implicits off

||| For this same authentic-control run, full width and owned paper
||| activation at every original strict-body cell imply one another.
public export
0 r290FullWidthIffStrictBody :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner, controlled : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  S (locatedActionOrdinal (r285OriginalRoleHit role)) = transitionCount (traceBeforeBlock block) ->
  (run : R285Sweep role block (actorBlockTransitionCount block)
    (o19InitialCursor nameEq keyEq protocol source bundle unique) (r286InitialPending bundle unique role)) ->
  {action : Action name key value world error} -> {expected : Parent name} -> (control : O19LocalControl controlled action) ->
  (row : R264ControlRow nameEq keyEq expected controlled control leftCell) ->
  R287RoleControlAt (orchestrationOrigin role) expected control row ->
  ((length (r285SweepSites run) = actorBlockTransitionCount block ->
    {a, b : SystemState name key value world error} -> (edge : Transition a b) ->
    OccursIn edge (blockBody block) -> (PaperActivationStep edge, transitionActor edge = rightOwner)),
   ((0 roster : {a, b : SystemState name key value world error} -> (edge : Transition a b) ->
     OccursIn edge (blockBody block) -> (PaperActivationStep edge, transitionActor edge = rightOwner)) ->
    length (r285SweepSites run) = actorBlockTransitionCount block))
r290FullWidthIffStrictBody bundle unique role block contact run control row authentic =
  (\full, edge, member => r290FullWidthGivesStrictBody bundle unique role block contact run full edge member,
   \roster => Builtin.snd (Builtin.snd (r289FullWidthFromRoster bundle unique role block contact run control row authentic roster)))
