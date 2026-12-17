module DGamma.L2R109CatalogAppend

import Data.List
import Data.Nat
import DGamma.Calculus
import DGamma.L2R5RootCatalog
import DGamma.L2R109CatalogRequests

%default total
%unbound_implicits off

||| Joining requests advances the suffix by the total number of physical
||| prefix cells, not by the number of roots in its catalog.
export
0 catalogAppend : {name, key, world, error : Type} -> {value : key -> Type} -> (offset : Nat) ->
  (front, tail : List (Action name key value world error, RuleTag)) ->
  catalogRequests offset (front ++ tail) = catalogRequests offset front ++ catalogRequests (offset + length front) tail
catalogAppend offset [] tail = cong (\start => catalogRequests start tail) (sym (plusZeroRightNeutral offset))
catalogAppend {name} {key} {world} {error} {value} offset ((op, _) :: rest) tail =
  trans (cong (rootCatalogStep offset op) (catalogAppend (S offset) rest tail))
    (trans (rootAppend op (catalogRequests (S offset) rest) (catalogRequests (S offset + length rest) tail))
      (cong (\start => rootCatalogStep offset op (catalogRequests (S offset) rest) ++ catalogRequests start tail)
        (plusSuccRightSucc offset (length rest))))
  where
    0 rootAppend : (action : Action name key value world error) ->
      (left, right : List (RootCatalogEntry name key world error value)) ->
      rootCatalogStep offset action (left ++ right) = rootCatalogStep offset action left ++ right
    rootAppend (OInsert _ Root _) left right = Refl
    rootAppend (OInsert _ (ChildOf _) _) left right = Refl
    rootAppend (ORetire _) left right = Refl
    rootAppend (ORemove _) left right = Refl
    rootAppend (LBegin _) left right = Refl
    rootAppend (LAdvance _) left right = Refl
    rootAppend (LDivert _) left right = Refl
    rootAppend (LLeave _) left right = Refl
    rootAppend (LUnload _) left right = Refl
