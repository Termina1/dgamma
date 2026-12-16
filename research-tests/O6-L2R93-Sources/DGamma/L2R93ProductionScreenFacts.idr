module DGamma.L2R93ProductionScreenFacts

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Facts on the scanner's literal input index: one permission at every
||| source and at the end, and the actual non-root observation at each edge.
public export
data ProductionScreenFacts : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (moving : Component key value world error) ->
  {0 a, z : SystemState name key value world error} -> (0 tape : Transitions a z) -> Type where
  ScreenEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
    {0 ne : DecEq name} -> {0 ke : DecEq key} -> {0 moving : Component key value world error} ->
    {0 at : SystemState name key value world error} ->
    (0 allowed : rootDeclaredProvisionsFree name key world error value ke moving at = True) ->
    ProductionScreenFacts ne ke moving (NoTransitions {state = at})
  ScreenStep : {name, key, world, error : Type} -> {value : key -> Type} ->
    {0 ne : DecEq name} -> {0 ke : DecEq key} -> {0 moving : Component key value world error} ->
    {0 a, b, z : SystemState name key value world error} -> {0 edge : Transition a b} -> {0 rest : Transitions b z} ->
    (0 allowed : rootDeclaredProvisionsFree name key world error value ke moving a = True) ->
    (0 internal : rootInputAtSource name key world error value ne (transitionAction edge) a = False) ->
    (0 later : ProductionScreenFacts ne ke moving rest) -> ProductionScreenFacts ne ke moving (MoreTransitions edge rest)
