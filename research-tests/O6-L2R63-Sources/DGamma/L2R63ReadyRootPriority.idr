module DGamma.L2R63ReadyRootPriority

import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Independent priority policy: prefer an available root birth to a
||| lifecycle edge, but do not reorder two root requests. Availability
||| and native replay are separate guards, not inferred from this score.
public export
readyRootPriority : {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> Action name key value world error -> Bool
readyRootPriority earlier (OInsert _ Root _) = isLifecycleAction earlier
readyRootPriority _ _ = False
