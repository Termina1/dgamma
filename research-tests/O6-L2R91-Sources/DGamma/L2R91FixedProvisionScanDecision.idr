module DGamma.L2R91FixedProvisionScanDecision

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R91ProvisionOverlapDecision

%default total
%unbound_implicits off

||| Pointwise declaration compatibility on one list of target rows.
export
0 fixedProvisionScanDecision : {name, key, world, error : Type} -> {value : key -> Type} ->
  (left, right : DecEq key) -> (decl : CoeffectSpec key) ->
  (rows : List (Binding name (FiberAt name key value world error))) ->
  provisionsDisjointFrom @{left} {name} {key} {world} {error} {value} decl rows =
  provisionsDisjointFrom @{right} {name} {key} {world} {error} {value} decl rows
fixedProvisionScanDecision left right decl [] = Refl
fixedProvisionScanDecision left right decl (Bind _ row :: rest) =
  cong2 (\a, b => not a && b) (provisionOverlapDecision left right decl (componentProvisions (fiberComponent row)))
    (fixedProvisionScanDecision left right decl rest)
