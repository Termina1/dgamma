module DGamma.L2R108ChildHeadReads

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

||| Read the actual child on both actual source states using the next edge's name
||| decision. The ordered frame identifies the first row in both states.
export
0 childHeadReads : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {root, chosen : name} ->
  {moving : Component key value world error} ->
  {child : Fiber name key value world error} ->
  (old, current : SystemState name key value world error) ->
  (0 frame : ChosenChildFrame chosen root moving child old current) ->
  (lookupFiber @{ne} {name} {key} {world} {error} {value}
    chosen (registry old) = Just child,
   lookupFiber @{ne} {name} {key} {world} {error} {value}
    chosen (registry current) = Just child)
childHeadReads {name} {key} {world} {error} {value} ne {root} {chosen} {moving} {child}
    (MkSystemState _ (MkCoeffectContext _ _)) (MkSystemState _ (MkCoeffectContext _ _)) frame =
  (trans (cong read (cong snapshotBindings (oldChildHead frame))) (atHead chosen (childTail frame) (decEq @{ne} chosen chosen) Refl Refl),
   trans (cong read (cong snapshotBindings (reachedChildHead frame)))
     (atHead chosen (Bind root (freshFiber moving Root) :: childTail frame) (decEq @{ne} chosen chosen) Refl Refl))
  where
    0 read : List (Binding name (FiberAt name key value world error)) -> Maybe (Fiber name key value world error)
    read = lookupEntries @{ne} {value = FiberAt name key value world error} chosen

    0 atHead : (head : name) -> (rest : List (Binding name (FiberAt name key value world error))) ->
      (decision : Dec (chosen = head)) -> (0 seen : decEq @{ne} chosen head = decision) ->
      (0 same : head = chosen) -> read (Bind head child :: rest) = Just child
    atHead _ _ (Yes Refl) seen _ = rewrite seen in Refl
    atHead _ _ (No contra) _ same = void (contra (sym same))
