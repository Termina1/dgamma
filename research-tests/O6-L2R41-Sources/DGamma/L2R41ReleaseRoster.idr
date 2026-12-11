module DGamma.L2R41ReleaseRoster

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R30LeafFrames
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Distinguish an original member from the item appended at the end.
export
0 splitSnocMember : {name : Type} -> {0 n, added : name} -> (word : List name) ->
  (0 present : Elem n (word ++ [added])) -> Either (Elem n word) (n = added)
splitSnocMember [] Here = Right Refl
splitSnocMember [] (There later) = absurd later
splitSnocMember (_ :: tail) Here = Left Here
splitSnocMember (_ :: tail) (There later) = case splitSnocMember tail later of
  Left member => Left (There member)
  Right appended => Right appended

||| Move one ready child to the end of the source-cut roster. Pairwise
||| distinctness follows structurally; no post-release readiness is assumed.
export
0 snocReadyRoster : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {owner, added : name} -> {source : Registry name key value world error} ->
  {word : List name} -> LeafRoster {name} {key} {world} {error} {value} ne owner source word ->
  ReadyLeaf name key world error value ne owner added source -> (0 fresh : Not (Elem added word)) ->
  LeafRoster {name} {key} {world} {error} {value} ne owner source (word ++ [added])
snocReadyRoster LeafRosterEnd item fresh = LeafRosterMore item absurd LeafRosterEnd
snocReadyRoster {added} (LeafRosterMore {child} {rest} first distinct tail) item fresh =
  LeafRosterMore first keepDistinct (snocReadyRoster tail item (\seen => fresh (There seen)))
  where
    0 keepDistinct : Elem child (rest ++ [added]) -> Void
    keepDistinct member = case splitSnocMember rest member of
      Left old => distinct old
      Right atEnd => fresh (replace {p = \n => Elem n (child :: rest)} atEnd Here)
