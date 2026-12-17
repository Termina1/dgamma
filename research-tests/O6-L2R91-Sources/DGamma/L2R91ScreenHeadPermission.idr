module DGamma.L2R91ScreenHeadPermission

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3

%default total
%unbound_implicits off

||| Project the first conjunct of the actual zero-offset screen, not an
||| occupancy or validity test. It is the evaluator's provision check.
export
0 screenHeadPermission : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (trail : DGamma.CP3.AvailabilityTrace name key world error value run) ->
  (0 accepted : DGamma.CP3.rootCutCompatible name key world error value ne ke comp 0 trail = True) ->
  provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value}
    (componentProvisions comp) (bindings (registry first)) = True
screenHeadPermission ne ke comp (DGamma.CP3.AvailabilityEnd state) accepted = accepted
screenHeadPermission {name} {key} {world} {error} {value} ne ke comp
  (DGamma.CP3.AvailabilityStep source (Fired sourceNe sourceKe action tag checked) rest later) accepted =
    firstConjunct (DGamma.CP3.rootDeclaredProvisionsFree name key world error value ke comp source)
      (not (DGamma.CP3.rootInputAtSource name key world error value ne action source) &&
        DGamma.CP3.rootCutCompatible name key world error value ne ke comp 0 later) accepted
  where
    0 firstConjunct : (head, tail : Bool) -> (0 both : (head && tail) = True) -> head = True
    firstConjunct True _ both = Refl
    firstConjunct False _ both = absurd both
