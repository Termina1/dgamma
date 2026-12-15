module DGamma.L2R71ProductionCutReadback

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R32ProductionCut

%default total
%unbound_implicits off

||| The executable AvailabilityTrace yields the same physical decision as
||| the proof-only reconstruction from its exact native tape. No equality
||| between independently assembled witnesses is needed.
export
0 productionCutReadback : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b : SystemState name key value world error} -> {run : Transitions a b} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  (trail : DGamma.CP3.AvailabilityTrace name key world error value run) -> (cut : Nat) ->
  DGamma.CP3.rootCutCompatible name key world error value ne ke comp cut trail =
  DGamma.CP3.rootCutCompatible name key world error value ne ke comp cut (productionTape run)
productionCutReadback ne ke comp (DGamma.CP3.AvailabilityEnd state) Z = Refl
productionCutReadback ne ke comp (DGamma.CP3.AvailabilityEnd state) (S n) = Refl
productionCutReadback ne ke comp (DGamma.CP3.AvailabilityStep source edge rest later) (S n) =
  productionCutReadback ne ke comp later n
productionCutReadback {name} {key} {world} {error} {value} ne ke comp
    (DGamma.CP3.AvailabilityStep source (Fired sourceNe sourceKe action tag checked) rest later) Z =
  cong (\remainder => DGamma.CP3.rootDeclaredProvisionsFree name key world error value ke comp source &&
    not (DGamma.CP3.rootInputAtSource name key world error value ne action source) && remainder)
    (productionCutReadback ne ke comp later 0)
