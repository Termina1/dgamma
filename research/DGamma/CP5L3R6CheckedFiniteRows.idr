module DGamma.CP5L3R6CheckedFiniteRows

import Data.List
import Data.List.Elem

%default total
%unbound_implicits off

||| Try each actual row. Either supply a proof at every listed coordinate
||| or report one genuine obstruction; no enumerability of all names is used.
export
0 l3r6CheckedFiniteRows :
  {name : Type} -> {row : name -> Type} -> {obstruction : Type} ->
  (names : List name) ->
  (0 decideRow : (actor : name) -> Either (row actor) obstruction) ->
  Either ((actor : name) -> Elem actor names -> row actor) obstruction
l3r6CheckedFiniteRows [] decideRow = Left (\actor, member => absurd member)
l3r6CheckedFiniteRows (first :: rest) decideRow =
  case decideRow first of
    Right absent => Right absent
    Left firstRow => case l3r6CheckedFiniteRows rest decideRow of
      Right absent => Right absent
      Left otherRows => Left (\actor, member => case member of
        Here => firstRow
        There later => otherRows actor later)
