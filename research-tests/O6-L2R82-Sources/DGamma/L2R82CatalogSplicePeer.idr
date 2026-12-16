module DGamma.L2R82CatalogSplicePeer

import Data.DPair
import Data.List
import Data.Maybe
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Follow any observed slot across one replacement in a shared list.
||| If the occurrence is the replaced slot, return the actual two rows;
||| otherwise the actual row is unchanged. No name equality is consulted.
export
0 catalogSplicePeer : {row : Type} -> (prior, later : List row) -> (from, to : row) ->
  (slot : Nat) -> (item : row) ->
  (0 read : head' (drop slot (prior ++ from :: later)) = Just item) ->
  (mate : row ** (head' (drop slot (prior ++ to :: later)) = Just mate,
    Either (item = mate) (item = from, mate = to)))
catalogSplicePeer [] later from to Z item read = (to ** (Refl, Right (sym (justInjective read), Refl)))
catalogSplicePeer [] later from to (S slot) item read = (item ** (read, Left Refl))
catalogSplicePeer (x :: xs) later from to Z item read = (item ** (read, Left Refl))
catalogSplicePeer (x :: xs) later from to (S slot) item read = catalogSplicePeer xs later from to slot item read
