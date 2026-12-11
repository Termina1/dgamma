module DGamma.L2R42Synthesis

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.L2R41ReleaseScript
import DGamma.L2R42Select
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| One actual occurrence removed while retaining the other actors in
||| order. This independent word-only certificate contains no script.
public export
data ReleasePick : {name : Type} -> name -> List name -> List name -> Type where
  PickFront : {name : Type} -> {chosen : name} -> {later : List name} ->
    ReleasePick chosen (chosen :: later) later
  PickSkip : {name : Type} -> {chosen : name} -> {before, rest : List name} ->
    (kept : name) -> ReleasePick chosen before rest -> ReleasePick chosen (kept :: before) (kept :: rest)

||| Select the first matching occurrence, or disprove every selection.
||| The retained word is the result of the search, not an input index.
export
pickRelease : {name : Type} -> (ne : DecEq name) -> (chosen : name) -> (before : List name) ->
  Dec (rest : List name ** ReleasePick chosen before rest)
pickRelease ne chosen [] = No (\(_ ** selected) => case selected of _ impossible)
pickRelease ne chosen (head :: tail) = case decEq @{ne} chosen head of
  Yes Refl => Yes (tail ** PickFront)
  No different => case pickRelease ne chosen tail of
    Yes (rest ** selected) => Yes (head :: rest ** PickSkip head selected)
    No absent => No (\(_ ** selected) => case selected of
      PickFront => different Refl
      PickSkip _ inner => absent (_ ** inner))
