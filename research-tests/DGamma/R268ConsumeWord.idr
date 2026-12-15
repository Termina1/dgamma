module DGamma.R268ConsumeWord

import Data.List
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.R240SealedHead
import DGamma.R259PhysicalWord
import DGamma.R262HeadAtCut
import DGamma.R262NativeWord
import DGamma.R268NativeCut
import DGamma.R268ReadWord

%default total
%unbound_implicits off

||| Read only the consecutive measured cells from the actual suffix.
||| Unlike a word ending at a pending-edge marker, this may finish at
||| the end of the tape and does not require any following edge.
public export
0 r268ConsumeWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final, start : SystemState name key value world error} ->
  (tape : Transitions initial final) -> (front : Transitions initial start) ->
  (suffix : Transitions start final) -> appendTransitions front suffix = tape ->
  (at : Nat) -> transitionCount front = at -> {word : List (Action name key value world error, RuleTag)} ->
  R259PhysicalWord tape at word -> R268ReadWord suffix word
r268ConsumeWord {start} tape front suffix exact at width R259PhysicalNil =
  MkR268ReadWord (MkR268NativeCut start NoTransitions suffix Refl Refl) R262NativeEnd
r268ConsumeWord tape front suffix exact at width (R259PhysicalCons site later) =
  case r262HeadAtCut tape front suffix exact at width site of
    (MkR240SuffixHead _ edge rest split action ** rule) =>
      case r268ConsumeWord tape (appendTransitions front (MoreTransitions edge NoTransitions)) rest
        (trans (appendTransitionsAssociative front (MoreTransitions edge NoTransitions) rest)
          (trans (cong (appendTransitions front) split) exact))
        (S at) (trans (transitionPrefixLength front edge) (cong S width)) later of
        MkR268ReadWord (MkR268NativeCut stop segment remaining count decomposes) labels =>
          MkR268ReadWord (MkR268NativeCut stop (MoreTransitions edge segment) remaining
            (cong S count) (trans (cong (MoreTransitions edge) decomposes) split))
            (R262NativeStep edge segment action rule labels)
