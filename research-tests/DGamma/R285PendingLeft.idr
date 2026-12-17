module DGamma.R285PendingLeft

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R285OriginalRoleHit
import DGamma.R285StoredOrdinal

%default total
%unbound_implicits off

||| A physically located left hit authenticated against the occurrence
||| selected by this original role. The role stays fixed across hops.
public export
record R285PendingLeft
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error}
  {nameEq : DecEq name} {keyEq : DecEq key} {leftOwner : name}
  {first, sourceLast, l0, l1 : SystemState name key value world error}
  {source : Transitions first sourceLast}
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source}
  {leftCell : Transition l0 l1}
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source)
  (role : R279BodyOrchestrationAt leftBlock leftCell) where
  constructor MkR285PendingLeft
  pendingHit : LocatedActionOccurrence (transitionAction leftCell) (cursorTrace prior)
  0 pendingOrigin : r285StoredOrdinal prior pendingHit = locatedActionOrdinal (r285OriginalRoleHit role)
