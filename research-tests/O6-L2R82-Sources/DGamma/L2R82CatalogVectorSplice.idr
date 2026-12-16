module DGamma.L2R82CatalogVectorSplice

import Data.List
import Data.List.Elem
import Data.Vect
import DGamma.L2R74ProjectRows
import DGamma.L2R76ProjectRowsList
import DGamma.L2R82VectListCons
import DGamma.L2R82VectListAppend

%default total
%unbound_implicits off

||| Project a common prefix read and a separate read on the chosen row
||| and suffix. The prefix reads agree only on actual prefix members.
export
0 catalogVectorSplice : {row, coordinate : Type} -> (beforeRead, read : row -> coordinate) ->
  (prior : List row) -> (chosen : row) -> (later : List row) ->
  (0 same : (entry : row) -> (0 member : Elem entry prior) -> beforeRead entry = read entry) ->
  toList (projectRows beforeRead prior ++ (read chosen :: projectRows read later)) = map read (prior ++ chosen :: later)
catalogVectorSplice {row} beforeRead read prior chosen later same =
  trans (vectListAppend (projectRows beforeRead prior) (read chosen :: projectRows read later))
    (trans (cong2 (++) (projectRowsList beforeRead prior)
      (trans (vectListCons (read chosen) (projectRows read later)) (cong (read chosen ::) (projectRowsList read later))))
      (joinMap prior same))
  where
    0 joinMap : (rows : List row) ->
      (0 agree : (entry : row) -> (0 member : Elem entry rows) -> beforeRead entry = read entry) ->
      map beforeRead rows ++ map read (chosen :: later) = map read (rows ++ chosen :: later)
    joinMap [] agree = Refl
    joinMap (x :: xs) agree = cong2 (::) (agree x Here) (joinMap xs (\row, member => agree row (There member)))
