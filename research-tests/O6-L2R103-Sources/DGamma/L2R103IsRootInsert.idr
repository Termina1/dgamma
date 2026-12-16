module DGamma.L2R103IsRootInsert

import DGamma.Calculus

%default total
%unbound_implicits off

||| Distinguish the label of an observed Root birth from other real edges.
public export
isRootInsert : {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> Bool
isRootInsert (OInsert _ Root _) = True
isRootInsert _ = False
