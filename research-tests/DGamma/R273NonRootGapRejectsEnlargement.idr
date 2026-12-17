module DGamma.R273NonRootGapRejectsEnlargement

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R239PhysicalTail
import DGamma.R268AfterMeasured
import DGamma.R268AppendReadWord
import DGamma.R268BeforeMeasured
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R268RibbonWord
import DGamma.R270OwnerImageRead
import DGamma.R273BundleRootAt
import DGamma.R273PrependPendingRead

%default total
%unbound_implicits off

||| A non-root native cell surviving between pending and the image
||| obstructs every ordered grammar on this exact enlarged suffix, not
||| just the particular fresh-key scanner. It need not be a Finish.
public export
0 r273NonRootGapRejectsEnlargement : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner, root : name} -> {component : Component key value world error} ->
  {initial, final, opened, coreEnd, before, after : SystemState name key value world error} ->
  {tape : Transitions initial final} -> {core : Transitions opened coreEnd} -> {edge : Transition before after} -> {pendingAt : Nat} ->
  (pending : R239MeasuredSite (OInsert root Root component) OInsertTag pendingAt tape) ->
  {ownerWord : List (Action name key value world error, RuleTag)} ->
  (ownerRead : R268ReadWord (cutBack (r268AfterMeasured pending)) ownerWord) ->
  {points : List Nat} -> (ribbon : R268ImageRibbon tape points) ->
  (window : R270OwnerImageRead (r268AfterMeasured pending) ownerRead ribbon) ->
  OccursIn edge (cutFront (readSplit ownerRead)) -> Not (RootOrchestrationStep nameEq edge) ->
  Not (OrderedForcedRootBundle nameEq owner core [] (cutFront (readSplit (r273PrependPendingRead pending (joinedRead window)))))
r273NonRootGapRejectsEnlargement {name} {key} {world} {error} {value} {component} {root} {edge} {pendingAt} {tape}
    pending {ownerWord} ownerRead ribbon window hit notRoot grammar =
  notRoot (r273BundleRootAt grammar (prepend pending (joinedRead window)
    (replace {p = \read => OccursIn edge (cutFront (readSplit read))} (sym (joinedExact window))
      (join ownerRead (imageRead window) hit))))
  where
    0 liftIntoAppend : {a, b, c : SystemState name key value world error} ->
      {front : Transitions a b} -> (back : Transitions b c) -> OccursIn edge front -> OccursIn edge (appendTransitions front back)
    liftIntoAppend back OccursHere = OccursHere
    liftIntoAppend back (OccursLater inTail) = OccursLater (liftIntoAppend back inTail)

    0 join : {xs, ys : List (Action name key value world error, RuleTag)} ->
      (left : R268ReadWord (cutBack (r268AfterMeasured pending)) xs) ->
      (right : R268ReadWord (cutBack (readSplit left)) ys) -> OccursIn edge (cutFront (readSplit left)) ->
      OccursIn edge (cutFront (readSplit (r268AppendReadWord left right)))
    join (MkR268ReadWord (MkR268NativeCut _ _ _ _ _) _) (MkR268ReadWord (MkR268NativeCut _ section _ _ _) _) native =
      liftIntoAppend section native

    0 prepend : (site : R239MeasuredSite (OInsert root Root component) OInsertTag pendingAt tape) ->
      {word : List (Action name key value world error, RuleTag)} -> (read : R268ReadWord (cutBack (r268AfterMeasured site)) word) ->
      OccursIn edge (cutFront (readSplit read)) -> OccursIn edge (cutFront (readSplit (r273PrependPendingRead site read)))
    prepend (MkR239MeasuredSite (MkLocatedActionOccurrence _ _ _ _ _ _ _) _ _)
        (MkR268ReadWord (MkR268NativeCut _ _ _ _ _) _) native = OccursLater native
