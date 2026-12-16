module DGamma.CP5L3R64GroupOriginal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61GroupActor
import DGamma.CP5L3R61Run
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R64GroupedOriginal
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Group one actor in the literal retained run. Compose the grouping
||| bridge with the already owned unary endpoint bridge on this original.
public export
0 l3r64GroupOriginal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  TraceIndependent name key world error value keyEq whole ->
  {word : List (L3R61Forward whole)} -> {source, image : EffectState name key value world} ->
  L3R62Inventory nameEq keyEq whole whole word -> L3R61Run whole word source image ->
  EffectStateRelated keyEq image (projectEffectState @{nameEq} last) ->
  L3R64GroupedOriginal nameEq keyEq whole actor source
l3r64GroupOriginal nameEq keyEq actor independent {word} inventory runs bridge =
  case l3r61GroupActor nameEq keyEq independent actor runs of
    (selected ** remaining ** cut ** reached ** (part, block, tail, related)) =>
      MkL3R64GroupedOriginal word selected remaining cut reached inventory part block tail
        (transitive (EffectStateEquivalence keyEq) related bridge)
