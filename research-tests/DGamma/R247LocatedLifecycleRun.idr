module DGamma.R247LocatedLifecycleRun

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R247LifecycleMark
import DGamma.R247LifecycleWord
import DGamma.R247LifecycleWordAppend
import DGamma.R247LifecycleMarkView
import DGamma.R247ObserveLifecycleMark
import DGamma.R247AcceptLifecycleRun
import DGamma.R247AcceptLocatedWord
import DGamma.R247MarkOutside
import DGamma.R247MarkActorBody
import Data.List
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Necessity of contiguity for the full production block grammar. This
||| is independent of terminal control, installation or activity tests.
public export
0 r247LocatedLifecycleRun :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {selected : name} ->
  {first, end : SystemState name key value world error} ->
  {trace : Transitions first end} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected trace) ->
  r247AcceptLifecycleRun False False (r247LifecycleWord nameEq selected trace) = True
r247LocatedLifecycleRun {name} {key} {world} {error} {value} {nameEq} {keyEq} {selected} block =
  trans (cong (r247AcceptLifecycleRun False False) (trans (cong (r247LifecycleWord nameEq selected) (sym (blockDecomposition block)))
    (trans (r247LifecycleWordAppend nameEq selected (traceBeforeBlock block)
      (MoreTransitions (beginTransition (blockOpening block)) (appendTransitions (blockBody block) (traceAfterBlock block))))
      (cong (\tail => r247LifecycleWord nameEq selected (traceBeforeBlock block) ++
        (r247LifecycleMark nameEq selected (beginTransition (blockOpening block)) :: tail))
        (r247LifecycleWordAppend nameEq selected (blockBody block) (traceAfterBlock block))))))
    (r247AcceptLocatedWord (r247LifecycleWord nameEq selected (traceBeforeBlock block))
      (r247LifecycleWord nameEq selected (MoreTransitions (beginTransition (blockOpening block)) (blockBody block))) (r247LifecycleWord nameEq selected (traceAfterBlock block))
      (r247MarkOutside nameEq selected (noEarlierLifecycle block))
      (headSafe (r247ObserveLifecycleMark nameEq selected (beginTransition (blockOpening block))) ::
        r247MarkActorBody nameEq selected (blockActorOnly block))
      (r247MarkOutside nameEq selected (noLaterLifecycle block)))
  where
    0 headSafe : {mark : Maybe Bool} -> R247LifecycleMarkView selected (beginTransition (blockOpening block)) mark -> Not (mark = Just False)
    headSafe (R247NonLifecycle _) same = case same of Refl impossible
    headSafe (R247SelectedLifecycle _ _) same = case same of Refl impossible
    headSafe (R247ForeignLifecycle _ wrong) _ = wrong Refl
