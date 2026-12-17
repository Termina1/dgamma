module DGamma.L2R108RootChildExclusion

import Data.DPair
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R72PhysicalCut
import DGamma.L2R108OriginalCheckedCells
import DGamma.L2R108ChildOccurrenceAtCut

%default total
%unbound_implicits off

||| The original late Root cannot be the original child at a distinct ordinal.
export
0 rootChildExclusion : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {0 ne : DecEq name} -> {0 ke : DecEq key} -> {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (0 cells : OriginalCheckedCells owner child (cutSuffix cut)) ->
  (0 unique : UniqueRawNameInsertions name key world error value ne ke tape) -> Not (root = child)
rootChildExclusion {owner} {child} {moving} birth cut cells unique Refl =
  case childOccurrenceAtCut birth cut cells of
    (comp ** (site ** (_, earlier))) => denySelf (locatedActionOrdinal site)
      (replace {p = \n => LT (locatedActionOrdinal site) n}
        (sym (uniqueInsertionPosition unique child (ChildOf owner) Root comp moving site birth)) earlier)
  where
    0 denySelf : (n : Nat) -> Not (LT n n)
    denySelf Z p = succNotLTEzero p
    denySelf (S n) (LTESucc p) = denySelf n p
