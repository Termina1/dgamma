module DGamma.CP5L3R61PrependCapturedPath

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R56ComposePath
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R61Forward
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Prefix a frame/foreign path without altering either the saved accumulator
||| or the original label word. No control edge becomes a callback.
public export
0 l3r61PrependCapturedPath :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last, start, cut, terminal : SystemState name key value world error} -> {whole : Transitions first last} ->
  {openingOrdinal : Nat} -> {component : Component key value world error} ->
  {startUndo, endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {letters : List (L3R61Forward whole)} ->
  L3R56ForeignPath keyEq actor whole (projectEffectState @{nameEq} start) (projectEffectState @{nameEq} cut) ->
  L3R61CapturedBlock nameEq keyEq actor whole openingOrdinal component terminal cut startUndo endUndo letters ->
  L3R61CapturedBlock nameEq keyEq actor whole openingOrdinal component terminal start startUndo endUndo letters
l3r61PrependCapturedPath {nameEq} {keyEq} {actor} {whole} {openingOrdinal} {component} {terminal} head
    (L3R61CapturedDone _ _ _ _ _ _ _ rest) =
  L3R61CapturedDone nameEq keyEq actor whole openingOrdinal component terminal (l3r56ComposePath head rest)
l3r61PrependCapturedPath {nameEq} {keyEq} {actor} {whole} {openingOrdinal} {component} {terminal} head
    (L3R61CapturedStep _ _ _ _ _ _ _ located native stamp sameEpisode landingLast rest captured) =
  L3R61CapturedStep nameEq keyEq actor whole openingOrdinal component terminal located native stamp sameEpisode landingLast
    (l3r56ComposePath head rest) captured
