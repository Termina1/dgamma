module DGamma.CP5L3R11ObserveOrdinaryComponents

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.Maybe

%default total
%unbound_implicits off

||| The ordinary endpoint constructor uses the very same component on both
||| sides. Renaming a fiber's references never renames its component program.
public export
0 l3r11ObserveOrdinaryComponents :
  {name, key, world, error : Type} -> {value : key -> Type} -> {observation : Type} ->
  {mapping : NameBijection name} -> {left, right : Maybe (Fiber name key value world error)} ->
  (observe : Component key value world error -> observation) ->
  MaybeFiberRelatedBy mapping left right ->
  map (\fiber => observe (fiberComponent fiber)) left =
  map (\fiber => observe (fiberComponent fiber)) right
l3r11ObserveOrdinaryComponents _ RenamedAbsent = Refl
l3r11ObserveOrdinaryComponents _ (RenamedPresent (RenamedFibers _ _ _ _ _ _ _ _ _ _ _)) = Refl
