module DGamma.L2R91FixedPairwiseDecision

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R91FixedProvisionScanDecision

%default total
%unbound_implicits off

||| Agreement of the actual pairwise provision fold on one target list.
export
0 fixedPairwiseDecision : {name, key, world, error : Type} -> {value : key -> Type} ->
  (left, right : DecEq key) -> (rows : List (Binding name (FiberAt name key value world error))) ->
  pairwiseProvisionInvariant @{left} {name} {key} {world} {error} {value} rows =
  pairwiseProvisionInvariant @{right} {name} {key} {world} {error} {value} rows
fixedPairwiseDecision left right [] = Refl
fixedPairwiseDecision left right (Bind _ row :: rest) =
  cong2 (\a, b => a && b) (fixedProvisionScanDecision left right (componentProvisions (fiberComponent row)) rest)
    (fixedPairwiseDecision left right rest)
