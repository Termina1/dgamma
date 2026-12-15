module DGamma.R272ExactWalkTally

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.R258RootCursor
import DGamma.R266CrossedWidth
import DGamma.R266NativeAdvance
import DGamma.R266ResidualPrefix
import DGamma.R272RemainingRequest

%default total
%unbound_implicits off

||| The strict R266 continuation requests the physical width of its
||| core. Each actual WidthMove passes that equality to its literal tail.
||| Neither a truncated raw Done nor a positive-width Stop is exhaustion.
public export
0 r272ExactWalkTally : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, width : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {core : Transitions start bound} -> (walk : R266ResidualPrefix old owner core width) ->
  (0 requestedAll : transitionCount core = width) ->
  transitionCount core = r266CrossedWidth walk + r272RemainingRequest walk
r272ExactWalkTally (R266WidthDone _) exact = exact
r272ExactWalkTally (R266WidthStop _ _ _ _) exact = exact
r272ExactWalkTally (R266WidthMove _ _ _ _ later) exact = cong S (r272ExactWalkTally later (cong pred exact))
