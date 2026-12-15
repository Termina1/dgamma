module DGamma.R273ReadEnlargedSuffix

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail
import DGamma.R268AfterMeasured
import DGamma.R268BeforeMeasured
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268ReadOnEqualSuffix
import DGamma.R268ReadWord
import DGamma.R268RibbonWord
import DGamma.R270OwnerImageRead
import DGamma.R273PendingInterval
import DGamma.R273PrependPendingRead

%default total
%unbound_implicits off

||| Read pending + native residue + original mapped image in one span.
||| Transport the actual dependent pre-pending exterior; no edges can
||| be silently skipped to make the enlarged bundle consecutive.
public export
0 r273ReadEnlargedSuffix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} ->
  {component : Component key value world error} -> {beginAt, pendingAt : Nat} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {pending : R239MeasuredSite (OInsert root Root component) OInsertTag pendingAt tape} ->
  (observed : R273PendingInterval nameEq keyEq owner root component beginAt pendingAt pending) ->
  {ownerWord : List (Action name key value world error, RuleTag)} ->
  (ownerRead : R268ReadWord (cutBack (r268AfterMeasured pending)) ownerWord) ->
  {points : List Nat} -> (ribbon : R268ImageRibbon tape points) ->
  R270OwnerImageRead (r268AfterMeasured pending) ownerRead ribbon ->
  R268ReadWord (exterior observed) ((OInsert root Root component, OInsertTag) :: (ownerWord ++ r268RibbonWord ribbon))
r273ReadEnlargedSuffix {pending} observed ownerRead ribbon window =
  r268ReadOnEqualSuffix (exteriorIsPending observed) (r273PrependPendingRead pending (joinedRead window))
