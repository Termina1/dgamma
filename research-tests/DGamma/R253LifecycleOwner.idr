module DGamma.R253LifecycleOwner

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Only lifecycle labels enter the fixture's owner-crossing search.
public export
r253LifecycleOwner :
  {key, world, error : Type} -> {value : key -> Type} ->
  (actor : Nat) -> Action Nat key value world error -> Bool
r253LifecycleOwner actor action = isLifecycleAction action && ((==) @{the (Eq Nat) %search} (actionOwner action) actor)
