module DGamma.R253ControlFreeCore

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R224LegacySyntax
import DGamma.R227EmptyRootSyntax
import DGamma.R253SegmentOccurrence
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect one actual actor core: all expanded child-control cases
||| supply real located controls, forbidden by the caller's exact history.
public export
0 r253ControlFreeCore :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} ->
  {initial, final : SystemState name key value world error} -> {core : Transitions initial final} ->
  (grammar : ActorLifecycleCore nameEq actor core) ->
  ((child : name) -> Not (LocatedActionOccurrence (ORetire child) core)) ->
  ((child : name) -> Not (LocatedActionOccurrence (ORemove child) core)) ->
  legacyCoreSyntax grammar = True
r253ControlFreeCore CoreLifecycleEnd noRetire noRemove = Refl
r253ControlFreeCore (CoreLifecycleStep step tail kind owned rest) noRetire noRemove =
  r253ControlFreeCore rest
    (\child, hit => noRetire child (r253SegmentOccurrence (MoreTransitions step NoTransitions) tail NoTransitions
      (cong (MoreTransitions step) (emptyRootRightIdentity tail)) hit))
    (\child, hit => noRemove child (r253SegmentOccurrence (MoreTransitions step NoTransitions) tail NoTransitions
      (cong (MoreTransitions step) (emptyRootRightIdentity tail)) hit))
r253ControlFreeCore (CoreYieldedRegistrationStep step tail label rest) noRetire noRemove =
  r253ControlFreeCore rest
    (\child, hit => noRetire child (r253SegmentOccurrence (MoreTransitions step NoTransitions) tail NoTransitions
      (cong (MoreTransitions step) (emptyRootRightIdentity tail)) hit))
    (\child, hit => noRemove child (r253SegmentOccurrence (MoreTransitions step NoTransitions) tail NoTransitions
      (cong (MoreTransitions step) (emptyRootRightIdentity tail)) hit))
r253ControlFreeCore (CoreChildRetireStep step tail child row found parent labelled rest) noRetire noRemove =
  void (noRetire child (MkLocatedActionOccurrence _ _ NoTransitions step tail labelled Refl))
r253ControlFreeCore (CoreChildRemoveStep step tail child row found parent labelled rest) noRetire noRemove =
  void (noRemove child (MkLocatedActionOccurrence _ _ NoTransitions step tail labelled Refl))
