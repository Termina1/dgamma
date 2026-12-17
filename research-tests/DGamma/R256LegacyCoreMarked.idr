module DGamma.R256LegacyCoreMarked

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.R224LegacySyntax
import DGamma.R256LegacyHeadExcluded
import DGamma.R256LegacyTail
import DGamma.R256YieldShape
import Decidable.Equality

%default total
%unbound_implicits off

||| Conversely, any semantic legacy spine on this real core marks its syntax.
public export
0 r256LegacyCoreMarked :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} ->
  {first, final : SystemState name key value world error} -> {body : Transitions first final} ->
  (grammar : ActorLifecycleCore nameEq actor body) -> LegacyActorOnly actor body ->
  legacyCoreSyntax grammar = True
r256LegacyCoreMarked CoreLifecycleEnd legacy = Refl
r256LegacyCoreMarked (CoreLifecycleStep _ _ _ _ tail) legacy =
  r256LegacyCoreMarked tail (r256LegacyTail legacy)
r256LegacyCoreMarked (CoreYieldedRegistrationStep _ _ _ tail) legacy =
  r256LegacyCoreMarked tail (r256LegacyTail legacy)
r256LegacyCoreMarked (CoreChildRetireStep _ _ child _ _ _ action _) legacy =
  void (r256LegacyHeadExcluded (ORetire child) action Refl legacy)
r256LegacyCoreMarked (CoreChildRemoveStep _ _ child _ _ _ action _) legacy =
  void (r256LegacyHeadExcluded (ORemove child) action Refl legacy)
