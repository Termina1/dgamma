module DGamma.CP5L3R61Lands

import DGamma.Calculus
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Forward
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Distinguish the successful terminal landing from the matched cases.
||| No predicate on the tag alone classifies it.
public export
0 l3r61Lands :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  L3R61Forward whole -> Bool
l3r61Lands (MkL3R61Forward _ _ _ _ _ _ _ _ _ (L3R61Matched _ _ _ _ _ _ _ _ _ _) _) = False
l3r61Lands (MkL3R61Forward _ _ _ _ _ _ _ _ _ (L3R61Landing _ _ _ _ _ _ _ _ _ _ _) _) = True
