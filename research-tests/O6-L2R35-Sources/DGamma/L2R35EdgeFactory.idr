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

||| Pointwise whole-fiber lookup agreement transports both sorts of actual
||| support edges. Neither proof-carrying registry is identified with the other.
export
0 supportEdgeAcrossLookups :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {left, right : SystemState name key value world error} -> {from, to : name} ->
  (0 same : (n : name) -> lookupFiber {name} {key} {world} {error} {value} @{ne} n (registry left) = lookupFiber {name} {key} {world} {error} {value} @{ne} n (registry right)) ->
  SupportEdge ne left from to -> SupportEdge ne right from to
supportEdgeAcrossLookups {from} {to} same (SupportPrecedence edge) = SupportPrecedence
  (MkPrecedenceEdge (edgeKey edge) (providerFiber edge) (consumerFiber edge)
    (trans (sym (same from)) (providerFound edge)) (trans (sym (same to)) (consumerFound edge))
    (providerDeclares edge) (consumerDeclares edge))
supportEdgeAcrossLookups {to} same (SupportParent edge) = SupportParent
  (MkParentSupportEdge (childFiber edge) (trans (sym (same to)) (childFound edge)) (childParent edge))
