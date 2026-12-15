module DGamma.L2R74ProjectRows

import Data.List
import Data.Vect

%default total
%unbound_implicits off

||| Structural ordered projection: one vector coordinate for each row in
||| physical catalog order. The empty/cons equations are judgmental.
public export
projectRows : {item, coordinate : Type} -> (item -> coordinate) -> (rows : List item) -> Vect (length rows) coordinate
projectRows read [] = []
projectRows read (row :: rows) = read row :: projectRows read rows
