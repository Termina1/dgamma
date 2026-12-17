module DGamma.L2R60NativeReplaceCrossing

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.L2R42Distinct
import DGamma.L2R60ObservedReplaceEntry

%default total
%unbound_implicits off

||| Distinct native registry row edits commute in the complete ordered
||| bindings representation. This is stronger than pointwise lookup.
export
0 nativeReplaceCrossing : {key : Type} -> {value : key -> Type} ->
  (ne : DecEq key) -> (left, right : key) -> (0 apart : Not (left = right)) ->
  (leftNext : value left) -> (rightNext : value right) -> (entries : List (Binding key value)) ->
  replaceEntries {key} {value} @{ne} left leftNext (replaceEntries {key} {value} @{ne} right rightNext entries) =
  replaceEntries {key} {value} @{ne} right rightNext (replaceEntries {key} {value} @{ne} left leftNext entries)
nativeReplaceCrossing ne left right apart leftNext rightNext [] = Refl
nativeReplaceCrossing {key} {value} ne left right apart leftNext rightNext (Bind current old :: tail) =
  case observeReleaseValue (decEq @{ne} left current) of
    (Yes chosen ** leftRead) => case chosen of
      Refl => case observeReleaseValue (decEq @{ne} right left) of
        (Yes same ** _) => void (apart (sym same))
        (No misses ** rightRead) => rewrite leftRead in rewrite rightRead in rewrite leftRead in Refl
    (No missesLeft ** leftRead) => case observeReleaseValue (decEq @{ne} right current) of
      (Yes chosen ** rightRead) => case chosen of
        Refl => rewrite rightRead in rewrite leftRead in rewrite rightRead in Refl
      (No missesRight ** rightRead) => rewrite leftRead in rewrite rightRead in rewrite leftRead in
        cong (\xs => Bind current old :: xs) (nativeReplaceCrossing ne left right apart leftNext rightNext tail)
