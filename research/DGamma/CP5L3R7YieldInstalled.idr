module DGamma.CP5L3R7YieldInstalled

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual ranked registration yield observes a Reloading parent at its
||| native insertion cut. This supplies the installed anchor, not a phase guess.
export
0 l3r7YieldInstalled :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {parent : name} ->
  {component : Component key value world error} ->
  {before : SystemState name key value world error} ->
  (yielded : ParentRegistrationYield protocol nameEq parent component before) ->
  installedAt @{nameEq} parent before = True
l3r7YieldInstalled yielded =
  rewrite parentFoundAtYield yielded in
  rewrite parentAtYield yielded in Refl
