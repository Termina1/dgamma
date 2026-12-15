module DGamma.R268AppendNativeWord

import Data.List
import DGamma.Calculus
import DGamma.R262NativeWord

%default total
%unbound_implicits off

||| Compose coverage at a shared native state, retaining every rule tag.
public export
0 r268AppendNativeWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, last : SystemState name key value world error} ->
  {left : Transitions first cut} -> {right : Transitions cut last} ->
  {xs, ys : List (Action name key value world error, RuleTag)} ->
  R262NativeWord left xs -> R262NativeWord right ys -> R262NativeWord (appendTransitions left right) (xs ++ ys)
r268AppendNativeWord R262NativeEnd rightWord = rightWord
r268AppendNativeWord {right} (R262NativeStep edge leftRest action rule leftWord) rightWord =
  R262NativeStep edge (appendTransitions leftRest right) action rule (r268AppendNativeWord leftWord rightWord)
