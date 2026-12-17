module DGamma.R274DropSelectedPair

import Data.List
import Data.List.Elem
import DGamma.Coeffects

%default total
%unbound_implicits off

||| Delete one named crossing from a unique roster. All and only the
||| other witnessed pairs remain; this is not deletion by an action label.
public export
0 r274DropSelectedPair : {a : Type} -> {chosen : a} -> (xs : List a) ->
  (slot : Elem chosen xs) -> UniqueKeys xs ->
  (UniqueKeys (dropElem xs slot),
   ({x : a} -> Elem x (dropElem xs slot) -> Elem x xs),
   ({x : a} -> Not (x = chosen) -> Elem x xs -> Elem x (dropElem xs slot)),
   Not (Elem chosen (dropElem xs slot)))
r274DropSelectedPair (_ :: rest) Here (UniqueCons fresh unique) =
  (unique, \member => There member, \different, member => retainHead different member, fresh)
  where
    0 retainHead : {x : a} -> Not (x = chosen) -> Elem x (chosen :: rest) -> Elem x rest
    retainHead different Here = void (different Refl)
    retainHead _ (There later) = later
r274DropSelectedPair (head :: rest) (There slot) (UniqueCons fresh unique) =
  case r274DropSelectedPair rest slot unique of
    (tailUnique, old, keep, noChosen) =>
      (UniqueCons (\hit => fresh (old hit)) tailUnique,
       \hit => embed old hit, \different, hit => retain keep different hit,
       \hit => absent noChosen hit Refl)
  where
    0 embed : ({x : a} -> Elem x (dropElem rest slot) -> Elem x rest) ->
      {x : a} -> Elem x (head :: dropElem rest slot) -> Elem x (head :: rest)
    embed old Here = Here
    embed old (There later) = There (old later)

    0 retain : ({x : a} -> Not (x = chosen) -> Elem x rest -> Elem x (dropElem rest slot)) ->
      {x : a} -> Not (x = chosen) -> Elem x (head :: rest) -> Elem x (head :: dropElem rest slot)
    retain keep _ Here = Here
    retain keep different (There later) = There (keep different later)

    0 absent : Not (Elem chosen (dropElem rest slot)) -> {x : a} ->
      Elem x (head :: dropElem rest slot) -> x = chosen -> Void
    absent missing Here same = fresh (replace {p = \item => Elem item rest} (sym same) slot)
    absent missing (There later) same = missing (replace {p = \item => Elem item (dropElem rest slot)} same later)
