module DGamma.R233PairSelection

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.R232ForcedTailExtension
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Select either of two physical windows by its actual member of the
||| two-actor roster. No state proof or name-only search is identified.
public export
0 r233SelectMemberWindow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {left, right : name} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left run) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right run) ->
  (selected : name) -> Elem selected [left,right] ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected run
r233SelectMemberWindow leftBlock rightBlock _ Here = leftBlock
r233SelectMemberWindow leftBlock rightBlock _ (There Here) = rightBlock
r233SelectMemberWindow leftBlock rightBlock _ (There (There absent)) = void (uninhabited absent)
