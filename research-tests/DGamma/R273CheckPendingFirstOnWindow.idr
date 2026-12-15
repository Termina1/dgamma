module DGamma.R273CheckPendingFirstOnWindow

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R239PhysicalTail
import DGamma.R268AfterMeasured
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R268RibbonWord
import DGamma.R270OwnerImageRead
import DGamma.R273CheckEnlargement
import DGamma.R273EnlargedChecks
import DGamma.R273PendingInterval
import DGamma.R273ReadEnlargedSuffix

%default total
%unbound_implicits off

||| Run the first-forced-cell test on the actual R270 join. Success
||| carries reasons and native installation at this exact enlarged cut;
||| use r273EnlargedBlock with checked prefix fields to materialize it.
public export
0 r273CheckPendingFirstOnWindow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} ->
  {component : Component key value world error} -> {beginAt, pendingAt : Nat} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {pending : R239MeasuredSite (OInsert root Root component) OInsertTag pendingAt tape} ->
  (observed : R273PendingInterval nameEq keyEq owner root component beginAt pendingAt pending) ->
  {ownerWord : List (Action name key value world error, RuleTag)} ->
  (ownerRead : R268ReadWord (cutBack (r268AfterMeasured pending)) ownerWord) ->
  {points : List Nat} -> (ribbon : R268ImageRibbon tape points) ->
  (window : R270OwnerImageRead (r268AfterMeasured pending) ownerRead ribbon) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  Maybe (R273EnlargedChecks observed (r273ReadEnlargedSuffix observed ownerRead ribbon window))
r273CheckPendingFirstOnWindow observed ownerRead ribbon window =
  r273CheckEnlargement observed (r273ReadEnlargedSuffix observed ownerRead ribbon window)
