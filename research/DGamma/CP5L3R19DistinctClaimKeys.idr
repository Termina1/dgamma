module DGamma.CP5L3R19DistinctClaimKeys

import DGamma.CP3
import DGamma.CP5L3R18DistinctRawClaims
import Data.List
import Data.List.Elem

%default total
%unbound_implicits off

||| Distinct raw sources remain distinct under the old forward bijection.
||| The target-side uniqueness comes directly from the raw claims check.
public export
0 l3r19DistinctClaimKeys : (old : NameBijection Nat) -> {claims : List (Nat, Nat)} ->
  L3R18DistinctRawClaims claims ->
  ( ((a, b : (Nat, Nat)) -> Elem a claims -> Elem b claims ->
      renameForward old (fst a) = renameForward old (fst b) -> a = b),
    ((a, b : (Nat, Nat)) -> Elem a claims -> Elem b claims -> snd a = snd b -> a = b) )
l3r19DistinctClaimKeys old distinct =
  ( \a, b, inA, inB, same => source distinct inA inB
      (trans (sym (renameLeftInverse old (fst a)))
        (trans (cong (renameBackward old) same) (renameLeftInverse old (fst b)))),
    \_, _, inA, inB, same => target distinct inA inB same )
  where
    0 source : {rows : List (Nat, Nat)} -> {a, b : (Nat, Nat)} ->
      L3R18DistinctRawClaims rows -> Elem a rows -> Elem b rows -> fst a = fst b -> a = b
    source L3R18NoClaims at _ _ = absurd at
    source (L3R18AddClaim _ _ _) Here Here _ = Refl
    source (L3R18AddClaim {remaining} fresh _ _) Here (There later) same =
      void (fresh (replace {p = \n => Elem n (map fst remaining)} (sym same) (elemMap fst later)))
    source (L3R18AddClaim {remaining} fresh _ _) (There later) Here same =
      void (fresh (replace {p = \n => Elem n (map fst remaining)} same (elemMap fst later)))
    source (L3R18AddClaim _ _ smaller) (There posA) (There posB) same = source smaller posA posB same

    0 target : {rows : List (Nat, Nat)} -> {a, b : (Nat, Nat)} ->
      L3R18DistinctRawClaims rows -> Elem a rows -> Elem b rows -> snd a = snd b -> a = b
    target L3R18NoClaims at _ _ = absurd at
    target (L3R18AddClaim _ _ _) Here Here _ = Refl
    target (L3R18AddClaim {remaining} _ fresh _) Here (There later) same =
      void (fresh (replace {p = \n => Elem n (map snd remaining)} (sym same) (elemMap snd later)))
    target (L3R18AddClaim {remaining} _ fresh _) (There later) Here same =
      void (fresh (replace {p = \n => Elem n (map snd remaining)} same (elemMap snd later)))
    target (L3R18AddClaim _ _ smaller) (There posA) (There posB) same = target smaller posA posB same
