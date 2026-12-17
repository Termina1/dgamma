module DGamma.R249ActionWord

import DGamma.Calculus

%default total
%unbound_implicits off

||| Native, unfiltered physical action word. Nothing is sorted or renamed.
public export
r249ActionWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 initial, final : SystemState name key value world error} ->
  Transitions initial final -> List (Action name key value world error)
r249ActionWord NoTransitions = []
r249ActionWord (MoreTransitions (Fired nameEq keyEq action tag checked) rest) =
  action :: r249ActionWord rest
