module DGamma.R288SweepPaperRoster

import Data.List
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R285PendingLeft
import DGamma.R285StoredOrdinal
import DGamma.R285Sweep
import DGamma.R285SweepSites
import DGamma.R286OriginalRightMember
import DGamma.R286ReadExactRightCase
import DGamma.R288OriginalPaperAt

%default total
%unbound_implicits off

||| Trace every successful seal to the original paper activation it
||| crossed. Use the actual seal's right index and stored pullback, not a
||| separately supplied roster, action-word match, or terminal guard.
public export
0 r288SweepPaperRoster :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} -> {role : R279BodyOrchestrationAt leftBlock leftCell} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {fuel : Nat} -> {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {pending : R285PendingLeft prior role} ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  (run : R285Sweep role block fuel prior pending) ->
  All (R288OriginalPaperAt block) (map (\site => Builtin.snd (Builtin.snd site)) (r285SweepSites run))
r288SweepPaperRoster _ R285FuelEnd = []
r288SweepPaperRoster _ (R285Blocked _ _ _) = []
r288SweepPaperRoster {leftOwner} {source} {block} {prior} bundle
    (R285Advanced request right _ offset bounded originalAt (step ** _) _ _ _ later) =
  case r286ReadExactRightCase {leftOwner} bundle prior block right offset bounded originalAt of
    Left (_, notPaper) => void (notPaper (reachedActivation step))
    Right (paper, _, owns) =>
      (request ** origin ** (Refl, r286OriginalRightMember prior block right offset bounded originalAt, paper,
        trans (o19TransitionActorOwner (locatedTransition origin))
          (trans (cong actionOwner (trans (locatedAction origin) (sym (locatedAction right))))
            (trans (sym (o19TransitionActorOwner (locatedTransition right))) owns)))) ::
      r288SweepPaperRoster bundle later
  where
    0 origin : LocatedActionOccurrence request source
    origin = replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) right
