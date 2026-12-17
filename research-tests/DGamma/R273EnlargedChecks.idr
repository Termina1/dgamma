module DGamma.R273EnlargedChecks

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R239PhysicalTail
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R273PendingInterval

%default total
%unbound_implicits off

||| Evidence specific to enlarging the *body*, not the whole operational
||| replacement. Every reason is over the literal pre-pending core.
public export
record R273EnlargedChecks
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, final : SystemState name key value world error} {tape : Transitions initial final}
  {owner, root : name} {component : Component key value world error} {beginAt, pendingAt : Nat}
  {pending : R239MeasuredSite (OInsert root Root component) OInsertTag pendingAt tape}
  (observed : R273PendingInterval nameEq keyEq owner root component beginAt pendingAt pending)
  {word : List (Action name key value world error, RuleTag)}
  (read : R268ReadWord (exterior observed) ((OInsert root Root component, OInsertTag) :: word)) where
  constructor MkR273EnlargedChecks
  0 firstRelease : AttachedRelease name key world error value nameEq owner (body observed) component
  0 orderedSuffix : OrderedForcedRootBundle nameEq owner (body observed) [] (cutFront (readSplit read))
  0 longerInstalled : InstalledTrace name key world error value nameEq keyEq owner
    (appendTransitions (body observed) (cutFront (readSplit read)))
  0 laterClear : NoLifecycleBy owner (cutBack (readSplit read))
