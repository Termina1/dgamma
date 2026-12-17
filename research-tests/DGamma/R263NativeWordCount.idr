module DGamma.R263NativeWordCount

import DGamma.Calculus
import DGamma.CP3
import DGamma.R262NativeWord
import Data.List

%default total
%unbound_implicits off

||| The measured target core counts native cells, not distinct requests.
public export
0 r263NativeWordCount : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {segment : Transitions first last} ->
  {word : List (Action name key value world error, RuleTag)} ->
  R262NativeWord segment word -> transitionCount segment = length word
r263NativeWordCount R262NativeEnd = Refl
r263NativeWordCount (R262NativeStep _ _ _ _ later) = cong S (r263NativeWordCount later)
