module DGamma.R285MovePending

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R284FindMovedLeft
import DGamma.R284MovedLeftOriginal
import DGamma.R284MovedLeftSite
import DGamma.R285OriginalRoleHit
import DGamma.R285PendingLeft
import DGamma.R285StoredOrdinal

%default total
%unbound_implicits off

||| Follow the crossed left itself onto the literal sealed cursor. Its
||| one-hop pullback and the stored extension keep the original role's
||| coordinate, independently of any right successor or future request.
export
0 r285MovePending :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {role : R279BodyOrchestrationAt leftBlock leftCell} ->
  (pending : R285PendingLeft prior role) ->
  {rightAction : Action name key value world error} ->
  {right : LocatedActionOccurrence rightAction (cursorTrace prior)} ->
  (accepted : R284CertifiedOA prior (pendingHit pending) right rightOwner) ->
  (moved : R284MovedLeftSite accepted **
    r285StoredOrdinal (nextCursor (DPair.fst accepted)) (movedLeft moved) =
      locatedActionOrdinal (r285OriginalRoleHit role))
r285MovePending pending accepted =
  case r284FindMovedLeft accepted of
    moved => (moved ** trans (r284MovedLeftOriginal accepted moved) (pendingOrigin pending))
