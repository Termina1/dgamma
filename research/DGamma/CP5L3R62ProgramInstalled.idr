module DGamma.CP5L3R62ProgramInstalled

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62ProgramAt

%default total
%unbound_implicits off

public export
0 l3r62ProgramInstalled :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {component : Component key value world error} -> {selected : List (L3R61Forward whole)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {life : Lifecycle key value world error name (dependencies (componentDependencies component)) (componentProvisions component)} ->
  L3R62ProgramAt {name} component selected undo life -> installed life = True
l3r62ProgramInstalled (L3R62Reloading _ _ _ _ _ _) = Refl
l3r62ProgramInstalled (L3R62Active _ _ _) = Refl
l3r62ProgramInstalled (L3R62Unloading _ _ _ _ _ _) = Refl
