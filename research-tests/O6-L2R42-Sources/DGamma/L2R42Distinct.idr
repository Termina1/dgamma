module DGamma.L2R42Distinct

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.L2R41ReleaseScript
import DGamma.L2R42Synthesis
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Pairwise distinctness is an independent property of the word.
public export
data DistinctReleaseWord : {name : Type} -> List name -> Type where
  DistinctNil : {name : Type} -> DistinctReleaseWord {name} []
  DistinctCons : {name : Type} -> {head : name} -> {tail : List name} ->
    (0 absent : Not (Elem head tail)) -> DistinctReleaseWord tail -> DistinctReleaseWord (head :: tail)

||| Every retained occurrence is from the actual source word.
export
0 pickedRetainedMember : {name : Type} -> {0 chosen, item : name} -> {before, rest : List name} ->
  ReleasePick chosen before rest -> (0 member : Elem item rest) -> Elem item before
pickedRetainedMember PickFront member = There member
pickedRetainedMember (PickSkip _ _) Here = Here
pickedRetainedMember (PickSkip _ inner) (There later) = There (pickedRetainedMember inner later)
