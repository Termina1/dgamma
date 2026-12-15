module DGamma.R250LifecycleRead

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Data.Maybe

%default total
%unbound_implicits off

||| A physical read on a native lifecycle-only segment is a lifecycle
||| request. This separates birth scans from A9 control classification.
public export
0 r250LifecycleRead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  LifecycleOnly tape -> (ordinal : Nat) -> (action : Action name key value world error) ->
  rawClosingActionAt name key world error value ordinal tape = Just action ->
  isLifecycleAction action = True
r250LifecycleRead LifecycleOnlyEnd ordinal action read = case read of Refl impossible
r250LifecycleRead (LifecycleOnlyStep (Fired ne ke request tag checked) rest allowed tail) Z action read =
  replace {p = \request => isLifecycleAction request = True} (justInjective read) allowed
r250LifecycleRead (LifecycleOnlyStep (Fired ne ke request tag checked) rest allowed tail) (S ordinal) action read =
  r250LifecycleRead tail ordinal action read
