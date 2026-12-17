module DGamma.R273EnlargedRange

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.R236NativeTape
import DGamma.R239PhysicalTail
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R273EnlargedBlock
import DGamma.R273EnlargedChecks
import DGamma.R273PendingChecks
import DGamma.R273PendingInterval

%default total
%unbound_implicits off

||| Enlarging the exact body keeps the left coordinate and extends the
||| half-open right coordinate by precisely the consumed native cells.
public export
0 r273EnlargedRange : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} ->
  {component : Component key value world error} -> {beginAt, pendingAt : Nat} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {pending : R239MeasuredSite (OInsert root Root component) OInsertTag pendingAt tape} ->
  (observed : R273PendingInterval nameEq keyEq owner root component beginAt pendingAt pending) ->
  (bare : R273PendingChecks observed) -> {word : List (Action name key value world error, RuleTag)} ->
  (read : R268ReadWord (exterior observed) ((OInsert root Root component, OInsertTag) :: word)) ->
  (enlarged : R273EnlargedChecks observed read) ->
  (transitionCount (traceBeforeBlock (r273EnlargedBlock observed bare read enlarged)) = beginAt,
   transitionCount (traceBeforeBlock (r273EnlargedBlock observed bare read enlarged)) +
     actorBlockTransitionCount (r273EnlargedBlock observed bare read enlarged) = S pendingAt + length word)
r273EnlargedRange {pendingAt} observed bare {word} read enlarged =
  (earlierAt observed,
   trans (sym (plusSuccRightSucc (transitionCount (earlier observed))
     (transitionCount (appendTransitions (body observed) (cutFront (readSplit read))))))
     (trans (cong (S (transitionCount (earlier observed)) +) (r236NativeAppendCount (body observed) (cutFront (readSplit read))))
       (trans (plusAssociative (S (transitionCount (earlier observed))) (transitionCount (body observed))
            (transitionCount (cutFront (readSplit read))))
         (trans (cong2 (+)
              (trans (cong (\count => S count + transitionCount (body observed)) (earlierAt observed)) (bodyEndAt observed))
              (cutWidth (readSplit read)))
           (sym (plusSuccRightSucc pendingAt (length word)))))))
