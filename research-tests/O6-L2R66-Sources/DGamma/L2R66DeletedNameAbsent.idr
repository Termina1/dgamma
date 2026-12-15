module DGamma.L2R66DeletedNameAbsent

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects

%default total
%unbound_implicits off

||| Native deletion removes the name; an observed positive lookup would
||| contradict its membership exclusion in the successor entries.
export
0 deletedNameAbsent : {name : Type} -> {row : name -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (cells : CoeffectContext name row) ->
  lookupBinding @{ne} actor (deleteBinding @{ne} actor cells) = Nothing
deletedNameAbsent {row} ne actor (MkCoeffectContext entries unique) =
  observe (lookupEntries @{ne} actor (deleteEntries @{ne} actor entries)) Refl
  where
    0 observe : (seen : Maybe (row actor)) ->
      (0 read : lookupEntries @{ne} actor (deleteEntries @{ne} actor entries) = seen) ->
      lookupEntries @{ne} actor (deleteEntries @{ne} actor entries) = Nothing
    observe Nothing read = read
    observe (Just cell) read = void (deletedKeyNotElem @{ne} actor entries unique
      (lookupJustElem @{ne} actor (deleteEntries @{ne} actor entries) cell read))
