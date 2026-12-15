module DGamma.R273PrependPendingRead

import Data.List
import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail
import DGamma.R262NativeWord
import DGamma.R268AfterMeasured
import DGamma.R268BeforeMeasured
import DGamma.R268NativeCut
import DGamma.R268ReadWord

%default total
%unbound_implicits off

||| Prefix the exact measured pending edge to a read of its own native
||| successor suffix. This is native concatenation, not label replay.
public export
0 r273PrependPendingRead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {at : Nat} ->
  (pending : R239MeasuredSite (OInsert root Root component) OInsertTag at tape) ->
  {word : List (Action name key value world error, RuleTag)} ->
  R268ReadWord (cutBack (r268AfterMeasured pending)) word ->
  R268ReadWord (cutBack (r268BeforeMeasured pending)) ((OInsert root Root component, OInsertTag) :: word)
r273PrependPendingRead (MkR239MeasuredSite (MkLocatedActionOccurrence _ _ _ edge _ action _) _ rule)
    (MkR268ReadWord (MkR268NativeCut stop segment later count exact) native) =
  MkR268ReadWord (MkR268NativeCut stop (MoreTransitions edge segment) later (cong S count)
    (cong (MoreTransitions edge) exact)) (R262NativeStep edge segment action rule native)
