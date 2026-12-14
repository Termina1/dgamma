module DGamma.R248TransportAllNameCut

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O20AllNameSynchronizationSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Reindex a produced cut only by literal endpoint equalities. This is
||| not a cast from run equivalence, support matching or the same inputs.
public export
0 r248TransportAllNameCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {renaming : NameBijection name} ->
  {left, right, replayed, canonical : SystemState name key value world error} ->
  left = replayed -> right = canonical ->
  O20AllNameCut name key world error value nameEq renaming left right ->
  O20AllNameCut name key world error value nameEq renaming replayed canonical
r248TransportAllNameCut Refl Refl cut = cut
