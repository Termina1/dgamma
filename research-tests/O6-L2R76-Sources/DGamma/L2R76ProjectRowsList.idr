module DGamma.L2R76ProjectRowsList

import Data.List
import Data.Vect
import DGamma.L2R74ProjectRows

%default total
%unbound_implicits off

||| The whole-vector projection, including the empty catalog.
export
0 projectRowsList : {item, coordinate : Type} -> (f : item -> coordinate) -> (rows : List item) ->
  toList (projectRows f rows) = map f rows
projectRowsList {item} {coordinate} f rows = go rows id
  where
    0 go : (rest : List item) -> (acc : List coordinate -> List coordinate) ->
      foldrImpl (::) [] acc (projectRows f rest) = acc (map f rest)
    go [] acc = Refl
    go (row :: rest) acc = go rest (acc . (f row ::))
