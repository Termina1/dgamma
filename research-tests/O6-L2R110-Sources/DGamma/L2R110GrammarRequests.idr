module DGamma.L2R110GrammarRequests

import Data.List
import Data.List.Quantifiers
import DGamma.Calculus
import DGamma.L2R75NativeRequests
import DGamma.L2R101RequestHead
import DGamma.L2R109OriginalSuffixGrammar
import DGamma.L2R109SuffixRequest

%default total
%unbound_implicits off

||| Generalize the original-suffix request read to R109's polymorphic
||| restricted grammar. No evaluator is used by this erased traversal.
export
0 grammarRequests : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  OriginalSuffixGrammar tape -> All (\req => SuffixRequest (fst req) (snd req)) (nativeRequests tape)
grammarRequests GrammarEnd = []
grammarRequests (GrammarStep edge {tail} syntax later) =
  replace {p = All (\req => SuffixRequest (fst req) (snd req))} (sym (requestHead edge tail)) (syntax :: grammarRequests later)
