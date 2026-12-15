module DGamma.R273PendingChecks

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R239PhysicalTail
import DGamma.R273PendingInterval

%default total
%unbound_implicits off

||| Evidence for a complete bare block ending just before the pending
||| edge. Every field is tied to the same reached native interval.
public export
record R273PendingChecks
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, final : SystemState name key value world error} {tape : Transitions initial final}
  {owner, root : name} {component : Component key value world error} {beginAt, pendingAt : Nat}
  {pending : R239MeasuredSite (OInsert root Root component) OInsertTag pendingAt tape}
  (observed : R273PendingInterval nameEq keyEq owner root component beginAt pendingAt pending) where
  constructor MkR273PendingChecks
  0 earlierClear : NoLifecycleBy owner (earlier observed)
  0 exteriorClear : NoLifecycleBy owner (exterior observed)
  0 installedBody : InstalledTrace name key world error value nameEq keyEq owner (body observed)
  0 activeFinally : supportedActiveAt @{nameEq} owner final = True
  0 ownedBody : ActorLifecycleCore nameEq owner (body observed)
