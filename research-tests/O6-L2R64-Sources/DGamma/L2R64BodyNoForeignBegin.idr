module DGamma.L2R64BodyNoForeignBegin

import Data.List
import Data.List.Quantifiers
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R23ChainWord

%default total
%unbound_implicits off

||| The frozen enlarged grammar cannot hide a foreign Begin in either
||| its actor core or its ordered orchestration-only attachment bundle.
export
0 bodyNoForeignBegin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {selected, intruder : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  (0 apart : Not (intruder = selected)) ->
  (0 grammar : ActorLifecycleOnly ne selected tape) ->
  All (\a => Not (a = LBegin intruder)) (chainWord tape)
bodyNoForeignBegin {name} {key} {world} {error} {value} {ne} {selected} {intruder} apart grammar = fromBody grammar
  where
    0 beginActor : {a, b : SystemState name key value world error} ->
      (edge : Transition a b) -> transitionAction edge = LBegin intruder -> transitionActor edge = intruder
    beginActor (Fired _ _ _ _ _) Refl = Refl

    0 cannot : {a, b : SystemState name key value world error} -> {label : Action name key value world error} ->
      (edge : Transition a b) -> transitionAction edge = label -> isLifecycleAction label = False ->
      Not (transitionAction edge = LBegin intruder)
    cannot edge reading quiet started = falseNotTrue (trans (sym (trans (cong isLifecycleAction reading) quiet))
      (cong isLifecycleAction started))
      where
        0 falseNotTrue : False = True -> Void
        falseNotTrue Refl impossible

    0 fromCore : {a, b : SystemState name key value world error} -> {body : Transitions a b} ->
      (0 core : ActorLifecycleCore ne selected body) -> All (\act => Not (act = LBegin intruder)) (chainWord body)
    fromCore CoreLifecycleEnd = []
    fromCore (CoreLifecycleStep edge@(Fired _ _ _ _ _) _ _ owner tail) =
      (\started => apart (trans (sym (beginActor edge started)) owner)) :: fromCore tail
    fromCore (CoreYieldedRegistrationStep edge@(Fired _ _ _ _ _) _ found tail) = cannot edge found Refl :: fromCore tail
    fromCore (CoreChildRetireStep edge@(Fired _ _ _ _ _) _ _ _ _ _ found tail) = cannot edge found Refl :: fromCore tail
    fromCore (CoreChildRemoveStep edge@(Fired _ _ _ _ _) _ _ _ _ _ found tail) = cannot edge found Refl :: fromCore tail

    0 fromBundle : {a, b, c, d : SystemState name key value world error} ->
      {core : Transitions a b} -> {body : Transitions c d} -> {history : List name} ->
      (0 bundle : OrderedForcedRootBundle ne selected core history body) -> All (\act => Not (act = LBegin intruder)) (chainWord body)
    fromBundle ForcedBundleEnd = []
    fromBundle (ForcedBundleInsert _ _ edge@(Fired _ _ _ _ _) _ exact _ tail) = cannot edge exact Refl :: fromBundle tail
    fromBundle (ForcedBundleRetire _ _ edge@(Fired _ _ _ _ _) _ _ _ _ exact tail) = cannot edge exact Refl :: fromBundle tail
    fromBundle (ForcedBundleRemove _ _ edge@(Fired _ _ _ _ _) _ _ _ _ exact tail) = cannot edge exact Refl :: fromBundle tail

    0 combine : {front, rest : List (Action name key value world error)} ->
      All (\act => Not (act = LBegin intruder)) front -> All (\act => Not (act = LBegin intruder)) rest ->
      All (\act => Not (act = LBegin intruder)) (front ++ rest)
    combine [] suffix = suffix
    combine (head :: tail) suffix = head :: combine tail suffix

    0 fromBody : {a, b : SystemState name key value world error} -> {body : Transitions a b} ->
      (0 owned : ActorLifecycleOnly ne selected body) -> All (\act => Not (act = LBegin intruder)) (chainWord body)
    fromBody (ActorWithoutForcedRoots _ core) = fromCore core
    fromBody (ActorWithForcedRoots core owned bundle forced) =
      replace {p = All (\act => Not (act = LBegin intruder))} (sym (chainWordAppend core bundle))
        (combine (fromCore owned) (fromBundle forced))
