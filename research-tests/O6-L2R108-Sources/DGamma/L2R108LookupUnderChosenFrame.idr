module DGamma.L2R108LookupUnderChosenFrame

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R108ChosenChildFrame

%default total
%unbound_implicits off

||| Pointwise read through the ordered two-head frame using the consumer
||| edge's actual decisions. No equality of decisions or registries.
export
0 lookupUnderNativeChildRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (wanted, root, chosen : name) ->
  (0 foreign : Not (wanted = root)) -> {moving : Component key value world error} ->
  {child : Fiber name key value world error} ->
  (0 old, reached : SystemState name key value world error) ->
  (0 frame : ChosenChildFrame chosen root moving child old reached) ->
  lookupFiber @{ne} {name} {key} {world} {error} {value} wanted (registry reached) =
    lookupFiber @{ne} {name} {key} {world} {error} {value} wanted (registry old)
lookupUnderNativeChildRoot {name} {key} {world} {error} {value} ne wanted root chosen foreign {moving} {child}
    (MkSystemState _ (MkCoeffectContext base _)) (MkSystemState _ (MkCoeffectContext rows _))
    (MkChosenChildFrame tail old reached) =
  trans (cong read (cong snapshotBindings reached))
    (trans (compareChild chosen (decEq @{ne} wanted chosen) Refl) (sym (cong read (cong snapshotBindings old))))
  where
    0 read : List (Binding name (FiberAt name key value world error)) -> Maybe (Fiber name key value world error)
    read = lookupEntries @{ne} {value = FiberAt name key value world error} wanted

    0 compareRoot : (decision : Dec (wanted = root)) -> (0 seen : decEq @{ne} wanted root = decision) ->
      read (Bind root (freshFiber moving Root) :: tail) = read tail
    compareRoot (Yes same) seen = absurd (foreign same)
    compareRoot (No _) seen = rewrite seen in Refl

    0 compareChild : (head : name) -> (decision : Dec (wanted = head)) -> (0 seen : decEq @{ne} wanted head = decision) ->
      read (Bind head child :: Bind root (freshFiber moving Root) :: tail) = read (Bind head child :: tail)
    compareChild _ (Yes Refl) seen = rewrite seen in Refl
    compareChild _ (No _) seen = rewrite seen in compareRoot (decEq @{ne} wanted root) Refl
