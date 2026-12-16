module DGamma.CP5L3R57ForwardFromYield

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import Data.Maybe

%default total
%unbound_implicits off

||| Read the successful image of the generated map from the full literal
||| stage outcome, which includes the forward coordinate.
public export
0 l3r57ForwardFromYield :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} -> {actor : name} ->
  (stage : IteratorStage name key world error value actor whole) ->
  {input, next : EffectState name key value world} -> {undo : PartialEffectMap name key value world} ->
  {continuation : IteratorContinuation key value world error} ->
  iteratorStageOutcome stage input = Just (IteratorYielded next undo continuation) ->
  runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator stage)) input = Just next
l3r57ForwardFromYield
    (StageFromAdvance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) succeeded =
  rewrite succeeded in Refl
