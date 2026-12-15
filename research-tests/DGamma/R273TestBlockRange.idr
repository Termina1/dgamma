module DGamma.R273TestBlockRange

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.R273AdditiveGap

%default total
%unbound_implicits off

||| Independently test the operational block's coordinate range. A hit
||| supplies precisely the bounded local coordinate used by the frozen
||| range-disjointness field; a miss identifies the actual exterior.
public export
0 r273TestBlockRange : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) -> (at : Nat) ->
  Either (Either (LT at (transitionCount (traceBeforeBlock block)))
                 (LTE (transitionCount (traceBeforeBlock block) + actorBlockTransitionCount block) at))
    (position : Nat ** (LTE (S position) (actorBlockTransitionCount block),
      transitionCount (traceBeforeBlock block) + position = at))
r273TestBlockRange block at = case isLTE (transitionCount (traceBeforeBlock block)) at of
  No before => Left (Left (notLTEImpliesGT before))
  Yes afterStart => case r273AdditiveGap (transitionCount (traceBeforeBlock block)) at afterStart of
    (position ** exact) => case isLT position (actorBlockTransitionCount block) of
      Yes inside => Right (position ** (inside, exact))
      No outside => Left (Right (replace {p = LTE (transitionCount (traceBeforeBlock block) + actorBlockTransitionCount block)} exact
        (plusLteMonotoneLeft (transitionCount (traceBeforeBlock block)) (actorBlockTransitionCount block) position
          (notLTImpliesGTE outside))))
