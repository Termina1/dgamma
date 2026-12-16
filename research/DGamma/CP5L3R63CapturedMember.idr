module DGamma.CP5L3R63CapturedMember

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R61Forward
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Read metadata from a literal member of a captured block. The ordinal is
||| the block's own Begin ordinal; this does not compare evidence by equality.
public export
0 l3r63CapturedMember :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, start, end, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {opening : Nat} -> {component : Component key value world error} ->
  {prior, undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {selected : List (L3R61Forward whole)} -> {letter : L3R61Forward whole} ->
  L3R61CapturedBlock nameEq keyEq actor whole opening component end start prior undo selected -> Elem letter selected ->
  (forwardNameEq letter = nameEq, forwardKeyEq letter = keyEq, forwardComponent letter = component,
   locatedActionOrdinal (episodeBegin (forwardEpisode letter)) = opening)
l3r63CapturedMember (L3R61CapturedDone _ _ _ _ _ _ _ _) member = case member of
  Here impossible
  There _ impossible
l3r63CapturedMember (L3R61CapturedStep _ _ _ _ _ _ _ _ _ _ sameOpening _ _ _) Here = (Refl, Refl, Refl, sameOpening)
l3r63CapturedMember (L3R61CapturedStep _ _ _ _ _ _ _ _ _ _ _ _ _ later) (There member) = l3r63CapturedMember later member
