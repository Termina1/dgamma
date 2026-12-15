module DGamma.R277SourceRightCut

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Read the production wrapper of the actual selected source block.
||| The no-bundle constructor yields the original core with an empty tail.
public export
0 r277SourceRightCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, last : SystemState name key value world error} -> {source : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  (end : SystemState name key value world error **
   core : Transitions (blockStart block) end **
   tail : Transitions end (blockEnd block) **
   (appendTransitions core tail = blockBody block,
    ActorLifecycleCore nameEq owner core,
    OrderedForcedRootBundle nameEq owner core [] tail))
r277SourceRightCut block = readBody (blockBody block) Refl (blockActorOnly block)
  where
    0 appendEmpty : {a, b : SystemState name key value world error} -> (spine : Transitions a b) ->
      appendTransitions spine NoTransitions = spine
    appendEmpty NoTransitions = Refl
    appendEmpty (MoreTransitions edge rest) = cong (MoreTransitions edge) (appendEmpty rest)

    0 readBody : (body : Transitions (blockStart block) (blockEnd block)) -> body = blockBody block ->
      ActorLifecycleOnly nameEq owner body ->
      (end : SystemState name key value world error **
       core : Transitions (blockStart block) end **
       tail : Transitions end (blockEnd block) **
       (appendTransitions core tail = blockBody block,
        ActorLifecycleCore nameEq owner core,
        OrderedForcedRootBundle nameEq owner core [] tail))
    readBody _ exact (ActorWithoutForcedRoots core grammar) =
      (blockEnd block ** core ** NoTransitions ** (trans (appendEmpty core) exact, grammar, ForcedBundleEnd))
    readBody _ exact (ActorWithForcedRoots core grammar tail ordered) =
      (_ ** core ** tail ** (exact, grammar, ordered))
