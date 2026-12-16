module DGamma.L2R74ProjectRowsAtJoin

import Data.List
import Data.Vect
import DGamma.L2R74ProjectRows

%default total
%unbound_implicits off

||| The structural vectors used by RootLexProgress read precisely the
||| ordinary list map over the entire native catalog, without reordering.
export
0 projectRowsAtJoin : {item, coordinate : Type} -> (read : item -> coordinate) ->
  (prior : List item) -> (chosen : item) -> (later : List item) ->
  toList (projectRows read prior ++ (read chosen :: projectRows read later)) = map read (prior ++ chosen :: later)
projectRowsAtJoin {item} {coordinate} read prior chosen later = walk prior id
  where
    0 onTail : (rows : List item) -> (go : List coordinate -> List coordinate) ->
      foldrImpl (::) [] go (projectRows read rows) = go (map read rows)
    onTail [] go = Refl
    onTail (x :: xs) go = onTail xs (go . (read x ::))

    0 walk : (rows : List item) -> (go : List coordinate -> List coordinate) ->
      foldrImpl (::) [] go (projectRows read rows ++ (read chosen :: projectRows read later)) = go (map read (rows ++ chosen :: later))
    walk [] go = onTail later (go . (read chosen ::))
    walk (x :: xs) go = walk xs (go . (read x ::))
