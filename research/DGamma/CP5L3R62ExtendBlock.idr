module DGamma.CP5L3R62ExtendBlock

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

||| Move a block's terminal cut along a supplied transfer. Its exact word,
||| opening ordinal, and both undo indices are unchanged.
public export
0 l3r62ExtendBlock :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last, start, cut, next : SystemState name key value world error} -> {whole : Transitions first last} ->
  {opening : Nat} -> {component : Component key value world error} ->
  {initial, current : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {selected : List (L3R61Forward whole)} ->
  L3R61CapturedBlock nameEq keyEq actor whole opening component cut start initial current selected ->
  L3R56ForeignPath keyEq actor whole (projectEffectState @{nameEq} cut) (projectEffectState @{nameEq} next) ->
  L3R61CapturedBlock nameEq keyEq actor whole opening component next start initial current selected
l3r62ExtendBlock {nameEq} {keyEq} {actor} {whole} {opening} {component} {next}
    (L3R61CapturedDone _ _ _ _ _ _ _ transfer) hop =
  L3R61CapturedDone nameEq keyEq actor whole opening component next (l3r56ComposePath transfer hop)
l3r62ExtendBlock {nameEq} {keyEq} {actor} {whole} {opening} {component} {next}
    (L3R61CapturedStep _ _ _ _ _ _ _ located native stamp ordinal terminal transfer rest) hop =
  L3R61CapturedStep nameEq keyEq actor whole opening component next located native stamp ordinal terminal transfer
    (l3r62ExtendBlock rest hop)
