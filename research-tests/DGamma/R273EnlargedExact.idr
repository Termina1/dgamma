module DGamma.R273EnlargedExact

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R239PhysicalTail
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R273PendingInterval

%default total
%unbound_implicits off

||| Enlarging the body consumes a literal subsegment of the previous
||| exterior. The whole tape and the checked Begin are unchanged.
public export
0 r273EnlargedExact : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} ->
  {component : Component key value world error} -> {beginAt, pendingAt : Nat} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {pending : R239MeasuredSite (OInsert root Root component) OInsertTag pendingAt tape} ->
  (observed : R273PendingInterval nameEq keyEq owner root component beginAt pendingAt pending) ->
  {word : List (Action name key value world error, RuleTag)} ->
  (read : R268ReadWord (exterior observed) word) ->
  appendTransitions (earlier observed) (MoreTransitions (beginTransition (opening observed))
    (appendTransitions (appendTransitions (body observed) (cutFront (readSplit read))) (cutBack (readSplit read)))) = tape
r273EnlargedExact observed read =
  trans (cong (\segment => appendTransitions (earlier observed) (MoreTransitions (beginTransition (opening observed)) segment))
    (trans (appendTransitionsAssociative (body observed) (cutFront (readSplit read)) (cutBack (readSplit read)))
      (cong (appendTransitions (body observed)) (cutExact (readSplit read))))) (intervalExact observed)
