module DGamma.CP5L3R61ForwardNotNeutral

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R60ForwardNotNeutral
import DGamma.CP5L3R60LandingCapture
import DGamma.CP5L3R60LandingNotNeutral
import DGamma.CP5L3R60NeutralCheck
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Forward
import DGamma.Metatheory

%default total
%unbound_implicits off

||| No successful stage, including a landing, can be silently consumed
||| by the neutral constructor for the same physical edge.
public export
0 l3r61ForwardNotNeutral :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (label : L3R61Forward whole) -> l3r60NeutralCheck (locatedTransition (forwardOccurrence label)) = False
l3r61ForwardNotNeutral (MkL3R61Forward _ _ _ _ _ _ _ _ _ (L3R61Matched _ _ _ _ _ _ _ _ _ native) _) =
  l3r60ForwardNotNeutral native
l3r61ForwardNotNeutral (MkL3R61Forward _ _ _ _ _ _ _ _ _ (L3R61Landing _ _ _ _ _ _ _ _ _ native edge) _) =
  rewrite edge in l3r60LandingNotNeutral native
