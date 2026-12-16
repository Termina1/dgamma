module DGamma.CP5L3R61SnocRun

import DGamma.Calculus
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61ForwardTransformation
import DGamma.CP5L3R61Run
import DGamma.Metatheory
import Data.List

%default total
%unbound_implicits off

public export
0 l3r61SnocRun :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {letters : List (L3R61Forward whole)} -> {source, middle, target : EffectState name key value world} ->
  L3R61Run whole letters source middle -> (label : L3R61Forward whole) ->
  (0 runs : runTraceEffectTransformation (l3r61ForwardTransformation label) middle = Just target) ->
  L3R61Run whole (letters ++ [label]) source target
l3r61SnocRun L3R61Nil label runs = L3R61Cons label runs L3R61Nil
l3r61SnocRun (L3R61Cons head ran rest) label runs = L3R61Cons head ran (l3r61SnocRun rest label runs)
