module DGamma.R286PhysicalHeadRoom

import Control.Relation
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R275BlockTapeCount

%default total
%unbound_implicits off

||| Derive room for the immediate physical successor from the original
||| block count and the reached cursor's actual length-preserving history.
public export
0 r286PhysicalHeadRoom :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, sourceLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  (leftAt, spent : Nat) -> S leftAt = transitionCount (traceBeforeBlock block) + spent ->
  LT spent (actorBlockTransitionCount block) -> LT (S leftAt) (transitionCount (cursorTrace prior))
r286PhysicalHeadRoom prior block leftAt spent physical inside =
  replace {p = LTE (S (S leftAt))} (sym (trans (o19FiniteTraceCount (cursorDerivation prior)) (r275BlockTapeCount block)))
    (replace {p = \at => LTE (S at) ((start + width) + transitionCount (traceAfterBlock block))} (sym physical)
      (transitive (replace {p = \at => LTE at (start + width)} (sym (plusSuccRightSucc start spent))
        (plusLteMonotoneLeft start (S spent) width inside))
        (lteAddRight (start + width))))
  where
    0 start : Nat
    start = transitionCount (traceBeforeBlock block)

    0 width : Nat
    width = actorBlockTransitionCount block
