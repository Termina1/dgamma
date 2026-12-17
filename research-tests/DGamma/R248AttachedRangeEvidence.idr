module DGamma.R248AttachedRangeEvidence

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back the geometry, key-release reason and ordered root controls
||| from the inspector's own grammar. The ordinals are global, not clipped
||| child coordinates. A non-singleton or differently shaped bundle is not
||| silently summarized as this restricted postlude.
public export
0 r248AttachedRangeEvidence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape ->
  Maybe (Nat, Nat, Nat, name, key, Nat, name, Nat, List (name, RuleTag))
r248AttachedRangeEvidence {name} {key} {world} {error} {value} block = readBody (blockActorOnly block)
  where
    0 readBody : {from, to : SystemState name key value world error} ->
      {body : Transitions from to} -> ActorLifecycleOnly nameEq owner body ->
      Maybe (Nat, Nat, Nat, name, key, Nat, name, Nat, List (name, RuleTag))
    readBody (ActorWithForcedRoots core grammar _
      (ForcedBundleInsert root _ born _ _ (KeyReleased release)
        (ForcedBundleRetire retiring _ retire _ _ _ _ _
          (ForcedBundleRemove removed _ remove _ _ _ _ _ ForcedBundleEnd)))) =
        Just (transitionCount (traceBeforeBlock block), transitionCount (blockBody block),
          transitionCount (traceAfterBlock block), releasedChild release, sharedProvision release,
          transitionCount (traceBeforeBlock block) + S (locatedActionOrdinal (releaseOccurrence release)),
          root, transitionCount (traceBeforeBlock block) + S (transitionCount core),
          [(root, transitionTag born), (retiring, transitionTag retire), (removed, transitionTag remove)])
    readBody _ = Nothing
