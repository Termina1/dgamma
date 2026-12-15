module DGamma.R265PrefixFinishActive

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R247LocatedCheckedEquation
import DGamma.R261AdvancePrefix
import DGamma.R263SourceBodyCut
import DGamma.R263SplitSourceBody
import DGamma.R264LocatedHead
import DGamma.R265ActiveAt
import DGamma.R265CheckedFinishActive
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow the observed Iter cells to the exact source Finish. The
||| active row lives at the state returned by the real R263 splitter.
public export
0 r265PrefixFinishActive : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {first, final : SystemState name key value world error} -> {body : Transitions first final} ->
  {word : List (Action name key value world error, RuleTag)} ->
  (leading : R261AdvancePrefix owner body word) ->
  AlignedTransitions name key world error value nameEq keyEq body ->
  R265ActiveAt nameEq owner (finishState (r263SplitSourceBody leading))
r265PrefixFinishActive nameEq keyEq owner {first}
    (R261PrefixFinish {middle} edge rest request tag) aligned =
  r265CheckedFinishActive nameEq keyEq owner first middle
    (trans (r247LocatedCheckedEquation nameEq keyEq aligned (r264LocatedHead edge rest request))
      (cong (\rule => Just (rule, middle)) tag))
r265PrefixFinishActive {name} {key} {world} {error} {value} nameEq keyEq owner
    (R261PrefixIter {word = later} edge rest request tag leading) aligned =
  liftRow (r263SplitSourceBody leading) Refl (r265PrefixFinishActive nameEq keyEq owner leading (remaining aligned))
  where
    0 remaining : {from, mid, to : SystemState name key value world error} ->
      {head : Transition from mid} -> {tail : Transitions mid to} ->
      AlignedTransitions name key world error value nameEq keyEq (MoreTransitions head tail) ->
      AlignedTransitions name key world error value nameEq keyEq tail
    remaining (AlignedStep _ _ _ _ evidence) = evidence

    0 liftRow : (seen : R263SourceBodyCut rest later) -> r263SplitSourceBody leading = seen ->
      R265ActiveAt nameEq owner (finishState seen) ->
      R265ActiveAt nameEq owner (finishState (r263SplitSourceBody (R261PrefixIter edge rest request tag leading)))
    liftRow (MkR263SourceBodyCut _ _ _ _ _) exact row = rewrite exact in row
