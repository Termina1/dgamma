module DGamma.CP5L3R60Run

import DGamma.Calculus
import DGamma.CP5L3R60Forward
import DGamma.CP5L3R60ForwardTransformation
import DGamma.Metatheory

%default total
%unbound_implicits off

||| A defined run of a literal retained word. A fresh input is permitted,
||| but every intermediate equation must be supplied at that very input.
||| Relatedness is kept separate from execution and never creates a letter.
public export
data L3R60Run :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (whole : Transitions first last) -> List (L3R60Forward whole) ->
  EffectState name key value world -> EffectState name key value world -> Type where
  L3R60Nil :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
    {source : EffectState name key value world} -> L3R60Run whole [] source source
  L3R60Cons :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
    {source, middle, target : EffectState name key value world} -> {tail : List (L3R60Forward whole)} ->
    (label : L3R60Forward whole) ->
    (0 runs : runTraceEffectTransformation (l3r60ForwardTransformation label) source = Just middle) ->
    L3R60Run whole tail middle target -> L3R60Run whole (label :: tail) source target
