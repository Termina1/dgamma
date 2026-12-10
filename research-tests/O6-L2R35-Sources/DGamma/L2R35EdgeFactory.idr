module DGamma.L2R35EdgeFactory

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| A complete single-edge classification, plus distinct endpoints, rules
||| out all longer paths. This uses actual edge endpoints, not enumeration.
export
0 singletonSupportPath :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {state : SystemState name key value world error} ->
  {parent, child, from, to : name} ->
  (0 distinct : Not (child = parent)) ->
  (0 onlyEdge : {a, b : name} -> SupportEdge ne state a b -> (a = parent, b = child)) ->
  SupportPath ne state from to -> (from = parent, to = child)
singletonSupportPath distinct onlyEdge (SupportPathOne edge) = onlyEdge edge
singletonSupportPath distinct onlyEdge (SupportPathMore edge (SupportPathOne following)) =
  void (distinct (trans (sym (snd (onlyEdge edge))) (fst (onlyEdge following))))
singletonSupportPath distinct onlyEdge (SupportPathMore edge (SupportPathMore following rest)) =
  void (distinct (trans (sym (snd (onlyEdge edge))) (fst (onlyEdge following))))
