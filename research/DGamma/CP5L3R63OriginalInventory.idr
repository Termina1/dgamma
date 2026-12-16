module DGamma.CP5L3R63OriginalInventory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R58AdvanceSplit
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62InitialInventory
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R63StepInventory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the complete unary inventory on the original itself. Traverse
||| the alignment structurally, moving its literal checked heads one by one
||| to the prefix. Neither an edge-shape plan nor an inventory is supplied.
public export
0 l3r63OriginalInventory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, last : SystemState name key value world error} -> (whole : Transitions first last) ->
  (0 empty : bindings (registry first) = []) -> (aligned : AlignedTransitions name key world error value nameEq keyEq whole) ->
  TraceIndependent name key world error value keyEq whole ->
  (retained : List (L3R61Forward whole) ** L3R62Inventory nameEq keyEq whole whole retained)
l3r63OriginalInventory {name} {key} {world} {error} {value} nameEq keyEq {first} {last} whole empty aligned independent =
  walk NoTransitions aligned Refl (l3r62InitialInventory nameEq keyEq whole empty)
  where
    0 rightEmpty : {from, to : SystemState name key value world error} ->
      (path : Transitions from to) -> appendTransitions path NoTransitions = path
    rightEmpty NoTransitions = Refl
    rightEmpty (MoreTransitions edge rest) = cong (MoreTransitions edge) (rightEmpty rest)

    0 walk : {cut : SystemState name key value world error} -> {suffix : Transitions cut last} ->
      (physical : Transitions first cut) -> {letters : List (L3R61Forward whole)} ->
      AlignedTransitions name key world error value nameEq keyEq suffix ->
      (0 split : appendTransitions physical suffix = whole) ->
      L3R62Inventory nameEq keyEq whole physical letters ->
      (retained : List (L3R61Forward whole) ** L3R62Inventory nameEq keyEq whole whole retained)
    walk physical {letters} AlignedEnd split current =
      (letters ** replace {p = \consumed => L3R62Inventory nameEq keyEq whole consumed letters}
        (trans (sym (rightEmpty physical)) split) current)
    walk physical (AlignedStep {first = before} {middle = afterState} action tag checked following tail) split current =
      case l3r63StepInventory nameEq keyEq empty aligned independent physical action tag checked following split current of
        (_ ** advanced) => walk
          (appendTransitions physical (MoreTransitions (Fired nameEq keyEq action tag checked) NoTransitions)) tail
          (l3r58AdvanceSplit physical (Fired {before} {afterState} nameEq keyEq action tag checked) following split) advanced
