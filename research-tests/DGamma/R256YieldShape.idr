module DGamma.R256YieldShape

import DGamma.Calculus

%default total
%unbound_implicits off

||| Only a child registration can be the yielded alternative of a legacy head.
public export
0 r256YieldShape : {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> Bool
r256YieldShape (OInsert _ (ChildOf _) _) = True
r256YieldShape _ = False
