module DGamma.CP5L3R13ReadControlHead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R13ControlHead
import DGamma.CP5L3R13ControlHeadWitness
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 l3r13ReadControlHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {site : Nat} -> {live : GenerationEnvironment name} ->
  {source : SystemState name key value world error} -> {action : Action name key value world error} ->
  {row : (Nat, Bool, RegistrationGeneration name)} ->
  L3R13ControlHeadWitness nameEq site live source action row ->
  Elem row (l3r13ControlHead nameEq site live source action)
l3r13ReadControlHead (L3R13ControlObserved actor False fiber parent stamp found child current) =
  rewrite found in rewrite child in rewrite current in Here
l3r13ReadControlHead (L3R13ControlObserved actor True fiber parent stamp found child current) =
  rewrite found in rewrite child in rewrite current in Here
