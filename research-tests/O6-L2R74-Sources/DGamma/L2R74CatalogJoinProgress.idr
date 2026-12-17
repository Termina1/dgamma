module DGamma.L2R74CatalogJoinProgress

import Data.List
import Data.List.Elem
import Data.Nat
import Data.Vect
import DGamma.Calculus
import DGamma.L2R5RootCatalog
import DGamma.L2R18PhaseLexMove
import DGamma.L2R74ProjectRows

%default total
%unbound_implicits off

||| Lift genuine selected-root decrease through exactly its physical rank
||| prefix. No decrease or equality is required of later coordinates.
export
0 catalogJoinProgress : {name, key, world, error : Type} -> {value : key -> Type} ->
  (prior, later : List (RootCatalogEntry name key world error value)) -> (root : name) ->
  (old, new : RootCatalogEntry name key world error value -> Nat) -> (older, newer : Nat) ->
  (0 each : (e : RootCatalogEntry name key world error value) -> (0 present : Elem e prior) -> old e = new e) ->
  (0 strict : LT newer older) ->
  RootLexProgress (projectRows catalogRoot prior ++ (root :: projectRows catalogRoot later)) root
    (projectRows new prior ++ (newer :: projectRows new later))
    (projectRows old prior ++ (older :: projectRows old later))
catalogJoinProgress [] later root old new older newer each strict = RootLexAt strict
catalogJoinProgress (row :: prior) later root old new older newer each strict =
  replace {p = \first => RootLexProgress (catalogRoot row :: (projectRows catalogRoot prior ++ (root :: projectRows catalogRoot later))) root
    (first :: (projectRows new prior ++ (newer :: projectRows new later)))
    (old row :: (projectRows old prior ++ (older :: projectRows old later)))}
    (each row Here) (RootLexPast (catalogJoinProgress prior later root old new older newer (\e, present => each e (There present)) strict))
