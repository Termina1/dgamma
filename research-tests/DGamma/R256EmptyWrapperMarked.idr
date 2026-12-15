module DGamma.R256EmptyWrapperMarked

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.R227EmptyRootSyntax
import DGamma.R256ForcedHeadExcluded
import DGamma.R256LegacyCoreMarked
import DGamma.R256SplitLegacyAppend
import Decidable.Equality

%default total
%unbound_implicits off

||| Missing converse of R227. This is not a converse for the old R248 gate.
public export
0 r256EmptyWrapperMarked :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} ->
  {first, final : SystemState name key value world error} -> {body : Transitions first final} ->
  (grammar : ActorLifecycleOnly nameEq actor body) -> LegacyActorOnly actor body ->
  legacyEmptyWrapperSyntax grammar = True
r256EmptyWrapperMarked (ActorWithoutForcedRoots _ grammar) legacy =
  r256LegacyCoreMarked grammar legacy
r256EmptyWrapperMarked (ActorWithForcedRoots core grammar NoTransitions _) legacy =
  r256LegacyCoreMarked grammar (fst (r256SplitLegacyAppend core NoTransitions legacy))
r256EmptyWrapperMarked (ActorWithForcedRoots core _ (MoreTransitions step rest) ordered) legacy =
  void (r256ForcedHeadExcluded ordered (snd (r256SplitLegacyAppend core (MoreTransitions step rest) legacy)))
