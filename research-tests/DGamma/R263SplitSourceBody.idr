module DGamma.R263SplitSourceBody

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R261AdvancePrefix
import DGamma.R263SourceBodyCut
import Data.List

%default total
%unbound_implicits off

||| Follow exactly the checked prefix constructors. At Finish retain the
||| actual rest, and do not read anything from the outside suffix.
public export
0 r263SplitSourceBody : {name, key, world, error : Type} -> {value : key -> Type} ->
  {owner : name} -> {first, final : SystemState name key value world error} ->
  {body : Transitions first final} -> {word : List (Action name key value world error, RuleTag)} ->
  R261AdvancePrefix owner body word -> R263SourceBodyCut body word
r263SplitSourceBody (R261PrefixFinish {middle} edge rest request rule) =
  MkR263SourceBodyCut middle (MoreTransitions edge NoTransitions) rest Refl Refl
r263SplitSourceBody (R261PrefixIter edge rest request rule leading) =
  case r263SplitSourceBody leading of
    MkR263SourceBodyCut finish consumed residue width exact =>
      MkR263SourceBodyCut finish (MoreTransitions edge consumed) residue (cong S width)
        (cong (MoreTransitions edge) exact)
