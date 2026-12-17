module DGamma.R266OccursOffset

import DGamma.Calculus
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Zero-based ordinal of a physical occurrence, independent of labels.
public export
0 r266OccursOffset : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last, before, next : SystemState name key value world error} ->
  {core : Transitions first last} -> {edge : Transition before next} -> OccursIn edge core -> Nat
r266OccursOffset OccursHere = Z
r266OccursOffset (OccursLater later) = S (r266OccursOffset later)
