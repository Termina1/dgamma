module DGamma.L2R64BlockWordSplit

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R23ChainWord

%default total
%unbound_implicits off

||| Read the trace word at the exact production opening; the body word
||| is contiguous between this Begin and the block's own suffix.
export
0 blockWordSplit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {selected : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value ne ke selected tape) ->
  chainWord (traceBeforeBlock block) ++ (LBegin selected :: (chainWord (blockBody block) ++ chainWord (traceAfterBlock block))) = chainWord tape
blockWordSplit {selected} block = trans
  (cong (\word => chainWord (traceBeforeBlock block) ++ (LBegin selected :: word))
    (sym (chainWordAppend (blockBody block) (traceAfterBlock block))))
  (trans (sym (chainWordAppend (traceBeforeBlock block)
    (MoreTransitions (beginTransition (blockOpening block)) (appendTransitions (blockBody block) (traceAfterBlock block)))))
    (cong chainWord (blockDecomposition block)))
