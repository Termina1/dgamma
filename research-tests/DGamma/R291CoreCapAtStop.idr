module DGamma.R291CoreCapAtStop

import Data.List
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R236NativeTape
import DGamma.R288OriginalPaperAt
import DGamma.R291SpendBoundByRelease

%default total
%unbound_implicits off

||| Strictly below the right core end, counting the opening: either no
||| tail exists, or its real earlier release bounds the serial prefix.
public export
0 r291CoreCapAtStop :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {owner : name} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  AlignedTransitions name key world error value nameEq keyEq source ->
  {cut : SystemState name key value world error} ->
  (core : Transitions (blockStart block) cut) -> (attached : Transitions cut (blockEnd block)) ->
  appendTransitions core attached = blockBody block ->
  OrderedForcedRootBundle nameEq owner core [] attached ->
  (spent : Nat) -> All (R288OriginalPaperAt block) (iterateN spent S (transitionCount (traceBeforeBlock block))) ->
  LT spent (actorBlockTransitionCount block) -> LT spent (S (transitionCount core))
r291CoreCapAtStop _ _ block _ core NoTransitions exact _ spent _ inside =
  replace {p = LT spent}
    (cong S (trans (sym (cong transitionCount exact))
      (trans (r236NativeAppendCount core NoTransitions) (plusZeroRightNeutral (transitionCount core))))) inside
r291CoreCapAtStop nameEq keyEq block aligned core (MoreTransitions head tail) exact ordered spent roster _ =
  case r291SpendBoundByRelease nameEq keyEq block aligned core head tail exact ordered spent roster of
    (_ ** _ ** _ ** _ ** _ ** (_, _, before, earlier)) => transitive (LTESucc before) earlier
