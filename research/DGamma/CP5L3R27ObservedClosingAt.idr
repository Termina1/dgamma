module DGamma.CP5L3R27ObservedClosingAt

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R18ClosingRow
import Decidable.Equality

%default total
%unbound_implicits off

||| Membership in the finite screen is weaker than compatibility: the
||| actual current discarded child only has to match the chosen component
||| observation. Exact component equality implies this test, not conversely.
public export
0 L3R27ObservedClosingAt :
  {name, key, world, error, observed : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  GenerationEnvironment name -> List (RegistrationGeneration name) ->
  SystemState name key value world error -> name ->
  (Component key value world error -> observed) -> observed -> Type
L3R27ObservedClosingAt nameEq live discarded finalState actor observe wanted =
  (row : L3R18ClosingRow nameEq live discarded finalState actor **
    observe (fiberComponent (cell row)) = wanted)
