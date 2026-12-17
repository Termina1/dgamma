module DGamma.L2R63ReplaceForeignHead

import Data.List
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects

%default total
%unbound_implicits off

||| Replacing a different registry row commutes with the genuine new
||| head on the ordered binding list. Registry proof terms are irrelevant.
export
0 replaceForeignHead : {name : Type} -> {row : name -> Type} ->
  (ne : DecEq name) -> (actor, inserted : name) ->
  (next : row actor) -> (fresh : row inserted) -> (entries : List (Binding name row)) ->
  (0 separate : Not (actor = inserted)) ->
  replaceEntries @{ne} actor next (Bind inserted fresh :: entries) =
    Bind inserted fresh :: replaceEntries @{ne} actor next entries
replaceForeignHead ne actor inserted next fresh entries separate = observe (decEq @{ne} actor inserted) Refl
  where
    0 observe : (decision : Dec (actor = inserted)) -> (0 exact : decEq @{ne} actor inserted = decision) ->
      replaceEntries @{ne} actor next (Bind inserted fresh :: entries) =
        Bind inserted fresh :: replaceEntries @{ne} actor next entries
    observe (Yes same) exact = absurd (separate same)
    observe (No _) exact = rewrite exact in Refl
