module DGamma.R271ReadRibbonSlots

import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail
import DGamma.R268ContiguousRibbon
import DGamma.R268ImageRibbon
import DGamma.R270RibbonCoverage
import DGamma.R271RibbonSlots

%default total
%unbound_implicits off

||| Read exact successive target ordinals from certified coverage, not
||| by comparing the labels of successive edges.
public export
0 r271ReadRibbonSlots : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {points : List Nat} -> (at : Nat) -> (ribbon : R268ImageRibbon tape points) ->
  R270RibbonCoverage at ribbon -> R271RibbonSlots at ribbon
r271ReadRibbonSlots at R268ImagesEnd () = ()
r271ReadRibbonSlots at (R268ImageThen _ _) (first, covered) = read at covered first
  where
    0 read : (slot : Nat) -> {left : Nat} -> {later : List Nat} ->
      {images : R268ImageRibbon tape (left :: later)} -> R268ContiguousRibbon images ->
      left = slot -> R271RibbonSlots slot images
    read slot (R268ContiguousLast site) exact = (trans (actualOrdinal site) exact, ())
    read slot (R268ContiguousNext site next tail) exact =
      (trans (actualOrdinal site) exact, read (S slot) tail (trans (sym next) (cong S exact)))
