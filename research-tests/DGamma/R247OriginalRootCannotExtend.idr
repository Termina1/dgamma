module DGamma.R247OriginalRootCannotExtend

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R239SourceTail
import DGamma.R240OriginalRootBegin
import DGamma.R247BundleHasNoLifecycle
import Decidable.Equality

%default total
%unbound_implicits off

||| On the original R239 tape the real foreign Begin immediately follows
||| the singleton root. Every contiguous extension of that bundle by one
||| or more edges would include this lifecycle cell, so no later root
||| control can be annexed to the same original ordered bundle.
public export
0 r247OriginalRootCannotExtend :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, actor, root : name} ->
  {component : Component key value world error} ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {end : SystemState name key value world error} -> (rest : Transitions (sourceOpened input) end) ->
  Not (OrderedForcedRootBundle nameEq owner (MoreTransitions (sourceCoreHead input) (sourceCoreTail input)) []
    (MoreTransitions (r240SourceRoot input) (MoreTransitions (beginTransition (sourceOpening input)) rest)))
r247OriginalRootCannotExtend input rest claimed =
  case r247BundleHasNoLifecycle claimed (OccursLater OccursHere) of
    Refl impossible
