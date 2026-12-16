module DGamma.CP5L3R60SnocRun

import DGamma.Calculus
import DGamma.CP5L3R60Forward
import DGamma.CP5L3R60ForwardTransformation
import DGamma.CP5L3R60Run
import DGamma.Metatheory
import Data.List

%default total
%unbound_implicits off

public export
0 l3r60SnocRun :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {letters : List (L3R60Forward whole)} -> {source, middle, target : EffectState name key value world} ->
  L3R60Run whole letters source middle -> (label : L3R60Forward whole) ->
  (0 runs : runTraceEffectTransformation (l3r60ForwardTransformation label) middle = Just target) ->
  L3R60Run whole (letters ++ [label]) source target
l3r60SnocRun L3R60Nil label runs = L3R60Cons label runs L3R60Nil
l3r60SnocRun (L3R60Cons head ran rest) label runs = L3R60Cons head ran (l3r60SnocRun rest label runs)
