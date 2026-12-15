module DGamma.R250NativeSupportEdge

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeParentRow
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| No provision-key precedence can exist. The genuine parent support
||| edge can only go 0 -> 3; in particular 1 and 2 have neither direction.
public export
0 r250NativeSupportEdge : {lower, upper : Nat} -> SupportEdge r45NameEq (r250Cut 12) lower upper ->
  (lower = 0, upper = 3)
r250NativeSupportEdge (SupportPrecedence edge) = case edgeKey edge of _ impossible
r250NativeSupportEdge {upper = Z} (SupportParent edge) =
  case trans (sym (childParent edge)) (r250NativeParentRow 0 (childFiber edge) (childFound edge)) of Refl impossible
r250NativeSupportEdge {upper = (S Z)} (SupportParent edge) =
  case trans (sym (childParent edge)) (r250NativeParentRow 1 (childFiber edge) (childFound edge)) of Refl impossible
r250NativeSupportEdge {upper = (S (S Z))} (SupportParent edge) =
  case trans (sym (childParent edge)) (r250NativeParentRow 2 (childFiber edge) (childFound edge)) of Refl impossible
r250NativeSupportEdge {upper = (S (S (S Z)))} (SupportParent edge) =
  case trans (sym (childParent edge)) (r250NativeParentRow 3 (childFiber edge) (childFound edge)) of Refl => (Refl, Refl)
r250NativeSupportEdge {upper = (S (S (S (S farther))))} (SupportParent edge) =
  case trans (sym (childParent edge)) (r250NativeParentRow (S (S (S (S farther)))) (childFiber edge) (childFound edge)) of Refl impossible
