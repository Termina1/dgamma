module DGamma.R273CheckEnlargement

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R239PhysicalTail
import DGamma.R262InspectExterior
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R269AlignedSegment
import DGamma.R273CheckInstalled
import DGamma.R273EnlargedChecks
import DGamma.R273EnlargedExact
import DGamma.R273FreshBundleReasons
import DGamma.R273PendingFirstRelease
import DGamma.R273PendingInterval

%default total
%unbound_implicits off

||| Try an empty-history first-pending bundle on this literal suffix;
||| recheck alignment and installation of the whole enlarged body, not
||| just the original prefix. Nothing is only a restricted scan failure.
public export
0 r273CheckEnlargement : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} ->
  {component : Component key value world error} -> {beginAt, pendingAt : Nat} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {pending : R239MeasuredSite (OInsert root Root component) OInsertTag pendingAt tape} ->
  (observed : R273PendingInterval nameEq keyEq owner root component beginAt pendingAt pending) ->
  {word : List (Action name key value world error, RuleTag)} ->
  (read : R268ReadWord (exterior observed) ((OInsert root Root component, OInsertTag) :: word)) ->
  AlignedTransitions name key world error value nameEq keyEq tape -> Maybe (R273EnlargedChecks observed read)
r273CheckEnlargement {nameEq} {keyEq} {owner} observed read aligned =
  case r273FreshBundleReasons nameEq keyEq owner (body observed) [] (cutFront (readSplit read)) of
    Nothing => Nothing
    Just grammar => case r262InspectExterior nameEq owner (cutBack (readSplit read)) of
      Left _ => Nothing
      Right clear => case r273CheckInstalled nameEq keyEq owner
          (appendTransitions (body observed) (cutFront (readSplit read)))
          (r269AlignedSegment
            (appendTransitions (earlier observed) (MoreTransitions (beginTransition (opening observed)) NoTransitions))
            (appendTransitions (body observed) (cutFront (readSplit read))) (cutBack (readSplit read))
            (trans (appendTransitionsAssociative (earlier observed)
              (MoreTransitions (beginTransition (opening observed)) NoTransitions)
              (appendTransitions (appendTransitions (body observed) (cutFront (readSplit read))) (cutBack (readSplit read))))
              (r273EnlargedExact observed read)) aligned) of
        Left _ => Nothing
        Right installed => Just (MkR273EnlargedChecks (r273PendingFirstRelease read grammar) grammar installed clear)
