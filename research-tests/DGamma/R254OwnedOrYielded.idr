module DGamma.R254OwnedOrYielded

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Native lifecycle ownership or a registration licensed by that owner.
||| The registration's action owner is the child, not its licensor.
public export
0 R254OwnedOrYielded :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  name -> Action name key value world error -> Type
R254OwnedOrYielded {name} {key} {world} {error} actor label = Either
  (isLifecycleAction label = True, actionOwner label = actor)
  (child : name ** component : Component key value world error ** label = OInsert child (ChildOf actor) component)
