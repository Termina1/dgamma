module DGamma.CP5L3R56ComposePath

import DGamma.Calculus
import DGamma.CP5L3R56ForeignPath
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Concatenate without changing either the observed cuts or the source
||| of any checked occurrence.
public export
0 l3r56ComposePath :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {source, middle, target : EffectState name key value world} ->
  L3R56ForeignPath keyEq actor whole source middle ->
  L3R56ForeignPath keyEq actor whole middle target ->
  L3R56ForeignPath keyEq actor whole source target
l3r56ComposePath L3R56Stay right = right
l3r56ComposePath (L3R56Bridge related tail) right = L3R56Bridge related (l3r56ComposePath tail right)
l3r56ComposePath (L3R56Actual before afterState nameEq keyEq action tag checked occurs foreignActor runs tail) right =
  L3R56Actual before afterState nameEq keyEq action tag checked occurs foreignActor runs (l3r56ComposePath tail right)
