module DGamma.R286OriginalBegin

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| The selected right block's actual opening, embedded by its own
||| full decomposition, not looked up by action label.
public export
0 r286OriginalBegin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, sourceLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  LocatedActionOccurrence (LBegin owner) source
r286OriginalBegin block = MkLocatedActionOccurrence _ _ (traceBeforeBlock block)
  (beginTransition (blockOpening block)) (appendTransitions (blockBody block) (traceAfterBlock block))
  Refl (blockDecomposition block)
