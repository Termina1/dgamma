module DGamma.L2R91MembershipDecision

import Data.List
import Decidable.Equality
import DGamma.Calculus

%default total
%unbound_implicits off

||| Compare only the finite membership Boolean used by native provision
||| and parent-chain checks, not the proof objects of either decision.
export
0 membershipDecision : {item : Type} -> (left, right : DecEq item) -> (wanted : item) ->
  (entries : List item) -> elemDec @{left} wanted entries = elemDec @{right} wanted entries
membershipDecision left right wanted [] = Refl
membershipDecision {item} left right wanted (head :: rest) =
  consume head (decEq @{left} wanted head) (decEq @{right} wanted head) Refl Refl
  where
    0 consume : (observed : item) -> (l, r : Dec (wanted = observed)) ->
      (0 readL : decEq @{left} wanted observed = l) -> (0 readR : decEq @{right} wanted observed = r) ->
      elemDec @{left} wanted (observed :: rest) = elemDec @{right} wanted (observed :: rest)
    consume _ (Yes Refl) (Yes Refl) readL readR = rewrite readL in rewrite readR in Refl
    consume _ (Yes same) (No diff) _ _ = void (diff same)
    consume _ (No diff) (Yes same) _ _ = void (diff same)
    consume _ (No _) (No _) readL readR = rewrite readL in rewrite readR in membershipDecision left right wanted rest
