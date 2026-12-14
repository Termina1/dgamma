module DGamma.R247OriginalRootRelease

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.R239SourceTail
import DGamma.R240OriginalRootBegin
import DGamma.R247FirstForcedRelease
import Decidable.Equality

%default total
%unbound_implicits off

||| Specialize to R239's authenticated original singleton: its reason is
||| a genuine removal on the original core, not a hypothesized release.
public export
0 r247OriginalRootRelease :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, actor, root : name} ->
  {component : Component key value world error} ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  AttachedRelease name key world error value nameEq owner
    (MoreTransitions (sourceCoreHead input) (sourceCoreTail input)) component
r247OriginalRootRelease input = r247FirstForcedRelease {edge = r240SourceRoot input} (sourceForced input) Refl
