module DGamma.L2R91ExactScreenPermission

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R32ProductionCut
import DGamma.L2R71ProductionCutReadback
import DGamma.L2R72PhysicalCut
import DGamma.L2R91ProductionScreenAtSplit
import DGamma.L2R91ScreenHeadPermission

%default total
%unbound_implicits off

||| Read back the screen on the literal indexed split. Equal ordinals of
||| unrelated cuts would not justify transporting the guard to their states.
export
0 exactScreenPermission : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  {ordinal : Nat} -> (cut : PhysicalCut run ordinal) ->
  (prior : DGamma.CP3.AvailabilityTrace name key world error value run) ->
  (0 accepted : DGamma.CP3.rootCutCompatible name key world error value ne ke comp ordinal prior = True) ->
  provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value}
    (componentProvisions comp) (bindings (registry (cutState cut))) = True
exactScreenPermission {name} {key} {world} {error} {value} ne ke comp {first} {last} cut prior accepted =
  screenHeadPermission ne ke comp (cutTrail cut)
    (trans (productionCutReadback ne ke comp (cutTrail cut) 0)
      (trans (sym (productionScreenAtSplit ne ke comp (cutPrefix cut) (cutSuffix cut)))
        (trans (cong (\n => splitRead n (appendTransitions (cutPrefix cut) (cutSuffix cut))) (cutCount cut))
          (trans (cong (splitRead _) (cutSplit cut)) (trans (sym (productionCutReadback ne ke comp prior _)) accepted)))))
  where
    0 splitRead : Nat -> Transitions first last -> Bool
    splitRead n tape = DGamma.CP3.rootCutCompatible name key world error value ne ke comp n (productionTape tape)
