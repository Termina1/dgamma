module DGamma.R256LegacyObstruction

import DGamma.Calculus
import DGamma.CP3
import DGamma.R256YieldShape

%default total
%unbound_implicits off

||| A forbidden action occurrence on the very tape being classified.
public export
record R256LegacyObstruction
  {name, key, world, error : Type} {value : key -> Type}
  {first, final : SystemState name key value world error}
  (body : Transitions first final) where
  constructor R256BlockedAt
  blockedAction : Action name key value world error
  blockedOccurrence : LocatedActionOccurrence blockedAction body
  0 blockedShape : (isLifecycleAction blockedAction || r256YieldShape blockedAction) = False
