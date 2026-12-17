module DGamma.R272RootBeforeLifeInBody

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19RootInputSeparationSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.R247BundleHasNoLifecycle

%default total
%unbound_implicits off

||| A root Insert cannot be a core cell, and all lifecycle cells lie
||| before the bundle. This holds for every possible forcing selection
||| and every core/bundle division of this same literal body.
public export
0 r272RootBeforeLifeInBody : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner, root : name} -> {component : Component key value world error} ->
  {start, end : SystemState name key value world error} -> {body : Transitions start end} ->
  {request : Action name key value world error} ->
  (input : LocatedActionOccurrence (OInsert root Root component) body) -> (life : LocatedActionOccurrence request body) ->
  LT (locatedActionOrdinal input) (locatedActionOrdinal life) -> isLifecycleAction request = True ->
  Not (ActorLifecycleOnly nameEq owner body)
r272RootBeforeLifeInBody input life earlier isLife (ActorWithoutForcedRoots _ core) =
  o19NoRootOccurrence (o19ExpandedCoreNoRoot core) (o19LocatedMember input) (RootInsertStep (locatedAction input))
r272RootBeforeLifeInBody input life earlier isLife (ActorWithForcedRoots core grammar bundle ordered) =
  case deletionLocatedAppendClassification core bundle input of
    DeletionLocatedInLeft local _ =>
      o19NoRootOccurrence (o19ExpandedCoreNoRoot grammar) (o19LocatedMember local) (RootInsertStep (locatedAction local))
    DeletionLocatedInRight local rootAt => case deletionLocatedAppendClassification core bundle life of
      DeletionLocatedInLeft leftLife lifeAt =>
        LTImpliesNotGTE (o19LocatedOrdinalBound leftLife)
          (replace {p = LTE (transitionCount core)} lifeAt
            (transitive (replace {p = LTE (transitionCount core)} (sym rootAt) (lteAddRight (transitionCount core)))
              (lteSuccLeft earlier)))
      DeletionLocatedInRight rightLife _ =>
        case trans (sym (r247BundleHasNoLifecycle ordered (o19LocatedMember rightLife)))
          (trans (cong isLifecycleAction (locatedAction rightLife)) isLife) of Refl impossible
