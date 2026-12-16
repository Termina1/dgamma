module DGamma.L2R82CatalogReadMember

import Data.List
import Data.List.Elem
import Data.Maybe
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Membership recovered from an observed physical list position.
export
0 catalogReadMember : {row : Type} -> (rows : List row) -> (slot : Nat) -> (item : row) ->
  (0 read : head' (drop slot rows) = Just item) -> Elem item rows
catalogReadMember [] Z item read = absurd read
catalogReadMember [] (S slot) item read = absurd read
catalogReadMember (x :: xs) Z item read = replace {p = \entry => Elem entry (x :: xs)} (justInjective read) Here
catalogReadMember (_ :: xs) (S slot) item read = There (catalogReadMember xs slot item read)
