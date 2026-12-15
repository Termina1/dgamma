module DGamma.R274RejectPendingFirstGrammar

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail
import DGamma.R268AfterMeasured
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R268RibbonWord
import DGamma.R270OwnerImageRead
import DGamma.R273PendingFirstRelease
import DGamma.R273PendingInterval
import DGamma.R273ReadEnlargedSuffix

%default total
%unbound_implicits off

||| Apply exclusion of every in-core release to exactly the R273
||| read of pending, original owner residue and the whole R270 join.
||| No negative search or gap-classification premise is required.
public export
0 r274RejectPendingFirstGrammar : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} ->
  {component : Component key value world error} -> {beginAt, pendingAt : Nat} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {pending : R239MeasuredSite (OInsert root Root component) OInsertTag pendingAt tape} ->
  (observed : R273PendingInterval nameEq keyEq owner root component beginAt pendingAt pending) ->
  {ownerWord : List (Action name key value world error, RuleTag)} ->
  (ownerRead : R268ReadWord (cutBack (r268AfterMeasured pending)) ownerWord) ->
  {points : List Nat} -> (ribbon : R268ImageRibbon tape points) ->
  (window : R270OwnerImageRead (r268AfterMeasured pending) ownerRead ribbon) ->
  Not (AttachedRelease name key world error value nameEq owner (body observed) component) ->
  Not (OrderedForcedRootBundle nameEq owner (body observed) []
    (cutFront (readSplit (r273ReadEnlargedSuffix observed ownerRead ribbon window))))
r274RejectPendingFirstGrammar observed ownerRead ribbon window impossibleRelease grammar =
  impossibleRelease (r273PendingFirstRelease (r273ReadEnlargedSuffix observed ownerRead ribbon window) grammar)
