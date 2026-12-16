module DGamma.L2R91ProvisionOverlapDecision

import Prelude.Interfaces
import Prelude.Types
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R91MembershipDecision

%default total
%unbound_implicits off

||| The provision checker only depends on the finite membership results.
export
0 provisionOverlapDecision : {key : Type} -> (left, right : DecEq key) -> (a, b : CoeffectSpec key) ->
  provisionOverlap @{left} a b = provisionOverlap @{right} a b
provisionOverlapDecision {key} left right a b = scan False (dependencies a)
  where
    step : DecEq key -> Bool -> key -> Bool
    step eq acc k = (<+>) @{Bool.Semigroup.Any} acc (elemDec @{eq} k (dependencies b))

    0 scan : (acc : Bool) -> (keys : List key) -> foldl (step left) acc keys = foldl (step right) acc keys
    scan acc [] = Refl
    scan acc (k :: ks) = trans
      (cong (\bit => foldl (step left) ((<+>) @{Bool.Semigroup.Any} acc bit) ks)
        (membershipDecision left right k (dependencies b)))
      (scan (step right acc k) ks)
