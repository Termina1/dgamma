module DGamma.R268AppendReadWord

import Data.List
import DGamma.Calculus
import DGamma.CP3
import DGamma.R236NativeTape
import DGamma.R268AppendNativeWord
import DGamma.R268NativeCut
import DGamma.R268ReadWord

%default total
%unbound_implicits off

||| Join two reads only when the second reads the first's literal suffix.
||| The resulting coverage and reconstruction include both segments.
public export
0 r268AppendReadWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {suffix : Transitions first last} ->
  {xs, ys : List (Action name key value world error, RuleTag)} ->
  (left : R268ReadWord suffix xs) -> R268ReadWord (cutBack (readSplit left)) ys -> R268ReadWord suffix (xs ++ ys)
r268AppendReadWord {xs} {ys} (MkR268ReadWord (MkR268NativeCut _ front middle n1 outer) word1)
    (MkR268ReadWord (MkR268NativeCut final segment tail n2 inner) word2) =
  MkR268ReadWord (MkR268NativeCut final (appendTransitions front segment) tail
    (trans (r236NativeAppendCount front segment) (trans (cong2 (+) n1 n2) (sym (appendLength xs ys))))
    (trans (appendTransitionsAssociative front segment tail) (trans (cong (appendTransitions front) inner) outer)))
    (r268AppendNativeWord word1 word2)
  where
    0 appendLength : {element : Type} -> (left, right : List element) -> length (left ++ right) = length left + length right
    appendLength [] right = Refl
    appendLength (_ :: rest) right = cong S (appendLength rest right)
