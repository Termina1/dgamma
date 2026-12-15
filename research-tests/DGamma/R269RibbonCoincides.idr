module DGamma.R269RibbonCoincides

import Data.List
import DGamma.Calculus
import DGamma.R239PhysicalTail
import DGamma.R268BeforeMeasured
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut

%default total
%unbound_implicits off

||| Equality of the physical start includes the dependent cut-state and
||| suffix, not merely the scalar R268 image ordinal.
public export
0 R269RibbonCoincides : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {points : List Nat} -> {at : Nat} -> R268NativeCut tape at -> R268ImageRibbon tape points -> Type
R269RibbonCoincides cut R268ImagesEnd = Unit
R269RibbonCoincides {final} {at} cut (R268ImageThen {at = imageAt} first _) =
  (imageAt = at, the (state : SystemState name key value world error ** Transitions state final)
    (cutState cut ** cutBack cut) = (cutState (r268BeforeMeasured first) ** cutBack (r268BeforeMeasured first)))
