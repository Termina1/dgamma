module DGamma.L2R36ChildSites

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R35LeafSuffix
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Locate the actual appended opening. The real prefix is retained
||| as the position, even if an equal action occurs somewhere else.
export
0 singletonLeafOpeningSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {0 start, cut, final : SystemState name key value world error} ->
  (past : Transitions start cut) ->
  (life : EmptyLeafLife {name} {key} {world} {error} {value} ne ke [actor] cut final) ->
  LocatedActionOccurrence (LBegin actor) (appendTransitions past (leafLifeTrace ne ke life))
singletonLeafOpeningSite ne ke actor {cut} {final} past (LeafLifeThen {opened} _ begins finishes LeafLifeDone) =
  MkLocatedActionOccurrence cut opened past (Fired ne ke (LBegin actor) LBeginTag begins)
    (MoreTransitions (Fired ne ke (LAdvance actor) LFinishTag finishes) NoTransitions) Refl Refl

||| Locate the same lifecycle's actual Finish one checked transition
||| later. Its prefix is the old native path plus that exact opening.
export
0 singletonLeafFinishSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {0 start, cut, final : SystemState name key value world error} ->
  (past : Transitions start cut) ->
  (life : EmptyLeafLife {name} {key} {world} {error} {value} ne ke [actor] cut final) ->
  LocatedActionOccurrence (LAdvance actor) (appendTransitions past (leafLifeTrace ne ke life))
singletonLeafFinishSite {name} {key} {world} {error} {value} ne ke actor {cut} {final} past
    (LeafLifeThen {opened} _ begins finishes LeafLifeDone) =
  MkLocatedActionOccurrence opened final (appendTransitions past (MoreTransitions opening NoTransitions))
    closing NoTransitions Refl
    (appendTransitionsAssociative past (MoreTransitions opening NoTransitions) (MoreTransitions closing NoTransitions))
  where
    0 opening : Transition cut opened
    opening = Fired ne ke (LBegin actor) LBeginTag begins
    0 closing : Transition opened final
    closing = Fired ne ke (LAdvance actor) LFinishTag finishes
