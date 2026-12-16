module DGamma.L2R78NativeRootQueries

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignOrchestration

%default total
%unbound_implicits off

||| Recover the actual fresh Inactive head from the checked Root. Both
||| provider selection and each committed provider-owned value frame hold
||| on that reached registry, not on a virtual insertion.
export
0 nativeRootQueries : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) ->
  (comp : Component key value world error) -> (old, new : SystemState name key value world error) ->
  (0 inserted : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) old = Just (OInsertTag, new)) ->
  ((wanted : key) -> providerOf @{ne} @{ke} {name} {key} {world} {error} {value} wanted (registry new) =
                     providerOf @{ne} @{ke} {name} {key} {world} {error} {value} wanted (registry old),
   (provider : name) -> (wanted : key) -> valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value}
     provider wanted (registry new) = valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value} provider wanted (registry old))
nativeRootQueries {name} {key} {world} {error} {value} ne ke root comp (MkSystemState ambient cells) new inserted =
  case foreignInsertPlanView ne ke root Root comp ambient cells OInsertTag new
    (checkedActionProjects ne ke (OInsert root Root comp) (MkSystemState ambient cells) new OInsertTag inserted) of
    MkForeignInsertPlanView absent _ =>
      (\wanted => providerOfInactiveInsert {name} {key} {world} {error} {value} ne ke wanted root comp Root cells absent,
       \provider, wanted => valueFromProviderInactiveInsert {name} {key} {world} {error} {value}
         ne ke provider wanted root comp Root cells absent)
