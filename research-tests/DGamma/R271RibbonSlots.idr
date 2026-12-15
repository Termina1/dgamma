module DGamma.R271RibbonSlots

import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail
import DGamma.R268ImageRibbon

%default total
%unbound_implicits off

||| Absolute target coordinates, with evidence for the actual occurrence
||| at every successor. An empty ribbon consumes no slot.
public export
0 R271RibbonSlots : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {points : List Nat} -> Nat -> R268ImageRibbon tape points -> Type
R271RibbonSlots at R268ImagesEnd = Unit
R271RibbonSlots at (R268ImageThen site later) =
  (locatedActionOrdinal (actualOccurrence site) = at, R271RibbonSlots (S at) later)
