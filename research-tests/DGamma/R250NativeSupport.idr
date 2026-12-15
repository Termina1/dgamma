module DGamma.R250NativeSupport

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exact support truth, not a row-count proxy: the real CP3 fixed point
||| includes the parent, both moved roots and the parent's generated child.
public export
0 r250NativeSupport : (actor : Nat) ->
  isSupported @{r45NameEq} @{r45KeyEq} actor (r250Cut 12) = (actor < 4)
r250NativeSupport Z = Refl
r250NativeSupport (S Z) = Refl
r250NativeSupport (S (S Z)) = Refl
r250NativeSupport (S (S (S Z))) = Refl
r250NativeSupport (S (S (S (S farther)))) = sym (notBelow farther)
  where
    0 notBelow : (offset : Nat) -> (S (S (S (S offset))) < 4) = False
    notBelow Z = Refl
    notBelow (S later) = Refl
