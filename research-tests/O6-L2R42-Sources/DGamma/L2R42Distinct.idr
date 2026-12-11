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

||| An actor unequal to the selected actor survives the physical pick.
export
0 otherMemberAfterPick : {name : Type} -> {0 chosen, item : name} -> {before, rest : List name} ->
  ReleasePick chosen before rest -> (0 different : Not (item = chosen)) ->
  (0 member : Elem item before) -> Elem item rest
otherMemberAfterPick PickFront different Here = void (different Refl)
otherMemberAfterPick PickFront _ (There later) = later
otherMemberAfterPick (PickSkip _ _) _ Here = Here
otherMemberAfterPick (PickSkip _ inner) different (There later) = There (otherMemberAfterPick inner different later)

||| The selected occurrence really occurs in the source.
export
0 pickedSourceMember : {name : Type} -> {0 chosen : name} -> {before, rest : List name} ->
  ReleasePick chosen before rest -> Elem chosen before
pickedSourceMember PickFront = Here
pickedSourceMember (PickSkip _ inner) = There (pickedSourceMember inner)

||| Picking one occurrence preserves distinctness of the remaining word.
export
0 pickedDistinct : {name : Type} -> {0 chosen : name} -> {before, rest : List name} ->
  ReleasePick chosen before rest -> (0 distinct : DistinctReleaseWord before) -> DistinctReleaseWord rest
pickedDistinct PickFront (DistinctCons _ others) = others
pickedDistinct (PickSkip _ inner) (DistinctCons fresh others) =
  DistinctCons (\seen => fresh (pickedRetainedMember inner seen)) (pickedDistinct inner others)

||| With distinct input, the selected actor is no longer present.
export
0 pickedMissingChosen : {name : Type} -> {0 chosen : name} -> {before, rest : List name} ->
  ReleasePick chosen before rest -> (0 distinct : DistinctReleaseWord before) -> (0 found : Elem chosen rest) -> Void
pickedMissingChosen PickFront (DistinctCons fresh _) found = fresh found
pickedMissingChosen (PickSkip _ inner) (DistinctCons fresh _) Here = fresh (pickedSourceMember inner)
pickedMissingChosen (PickSkip _ inner) (DistinctCons _ others) (There later) = pickedMissingChosen inner others later

||| Completeness of the occurrence relation from actual finite membership.
export
0 pickFromMember : {name : Type} -> {0 chosen : name} -> (before : List name) ->
  (0 member : Elem chosen before) -> (rest : List name ** ReleasePick chosen before rest)
pickFromMember (_ :: tail) Here = (tail ** PickFront)
pickFromMember (head :: tail) (There later) = case pickFromMember tail later of
  (rest ** inner) => (head :: rest ** PickSkip head inner)

||| Retain the equation between a computation and its inspected result.
export
0 observeReleaseValue : {a : Type} -> (value : a) -> (observed : a ** value = observed)
observeReleaseValue value = (value ** Refl)
