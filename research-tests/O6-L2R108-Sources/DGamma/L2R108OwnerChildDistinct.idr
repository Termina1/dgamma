module DGamma.L2R108OwnerChildDistinct

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R108ChildSourceGuards

%default total
%unbound_implicits off

||| One actual child insertion sees its own name absent and its parent present.
export
0 ownerChildDistinct : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child : name) ->
  (comp : Component key value world error) -> (a, b : SystemState name key value world error) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (OInsert child (ChildOf owner) comp) a = Just (OInsertTag, b)) ->
  Not (owner = child)
ownerChildDistinct {name} {key} {world} {error} {value} ne ke owner child comp a b actual same =
  case childSourceGuards ne ke owner child comp a b actual of
    (absent, both) => absurd (contradiction absent (sym (cong (\n => parentPresent @{ne} {name} {key} {world} {error} {value}
      (ChildOf n) (registry a)) same)) both)
  where
    0 contradiction : (0 absent : lookupFiber @{ne} {name} {key} {world} {error} {value} child (registry a) = Nothing) ->
      (0 sameParent : parentPresent @{ne} {name} {key} {world} {error} {value} (ChildOf child) (registry a) =
      parentPresent @{ne} {name} {key} {world} {error} {value} (ChildOf owner) (registry a)) ->
      (0 accepted : (parentPresent @{ne} {name} {key} {world} {error} {value} (ChildOf owner) (registry a) &&
        provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value} (componentProvisions comp) (bindings (registry a))) = True) -> False = True
    contradiction absent back accepted = trans (sym collapsed) accepted
      where
        0 collapsed : (parentPresent @{ne} {name} {key} {world} {error} {value} (ChildOf owner) (registry a) &&
          provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value} (componentProvisions comp) (bindings (registry a))) = False
        collapsed = cong (\parent => parent && provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value}
          (componentProvisions comp) (bindings (registry a))) (trans (sym back) (cong isJust absent))
