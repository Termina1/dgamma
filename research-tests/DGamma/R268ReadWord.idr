module DGamma.R268ReadWord

import Data.List
import DGamma.Calculus
import DGamma.R262NativeWord
import DGamma.R268NativeCut

%default total
%unbound_implicits off

||| Literal prefix of a real suffix. Its labelled edges cover the whole
||| chosen word, and the unconsumed suffix remains part of the split.
public export
record R268ReadWord
  {name, key, world, error : Type} {value : key -> Type}
  {initial, final : SystemState name key value world error}
  (suffix : Transitions initial final) (word : List (Action name key value world error, RuleTag)) where
  constructor MkR268ReadWord
  readSplit : R268NativeCut suffix (length word)
  0 readWord : R262NativeWord (cutFront readSplit) word
