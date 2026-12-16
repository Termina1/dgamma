module DGamma.L2R101GrammarRequests

import Data.List
import Data.List.Quantifiers
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R75NativeRequests
import DGamma.L2R100OriginalSuffixGrammar
import DGamma.L2R100SuffixRequest
import DGamma.L2R101RequestHead

%default total
%unbound_implicits off

||| Read only the exact requests of the admitted original suffix. This
||| does not evaluate the original or reached post-packet tape.
export
0 grammarRequests : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  OriginalSuffixGrammar tape -> All (\req => SuffixRequest (fst req) (snd req)) (nativeRequests tape)
grammarRequests GrammarEnd = []
grammarRequests (GrammarStep edge {tail} syntax later) =
  replace {p = All (\req => SuffixRequest (fst req) (snd req))} (sym (requestHead edge tail)) (syntax :: grammarRequests later)
