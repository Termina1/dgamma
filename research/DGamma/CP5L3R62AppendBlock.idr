module DGamma.CP5L3R62AppendBlock

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Lands
import DGamma.CP5L3R61PrependCapturedPath
import DGamma.Metatheory
import Data.List
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Join at the very same physical cut and undo. A prefix which already
||| contains a landing cannot gain new captures through this operation.
public export
0 l3r62AppendBlock :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last, start, cut, next : SystemState name key value world error} -> {whole : Transitions first last} ->
  {opening : Nat} -> {component : Component key value world error} ->
  {initial, current, finalUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {earlier, later : List (L3R61Forward whole)} ->
  All (\letter => l3r61Lands letter = False) earlier ->
  L3R61CapturedBlock nameEq keyEq actor whole opening component cut start initial current earlier ->
  L3R61CapturedBlock nameEq keyEq actor whole opening component next cut current finalUndo later ->
  L3R61CapturedBlock nameEq keyEq actor whole opening component next start initial finalUndo (earlier ++ later)
l3r62AppendBlock [] (L3R61CapturedDone _ _ _ _ _ _ _ transfer) tail = l3r61PrependCapturedPath transfer tail
l3r62AppendBlock {nameEq} {keyEq} {actor} {whole} {opening} {component} {next}
    (notLand :: tests) (L3R61CapturedStep _ _ _ _ _ _ _ located native stamp ordinal _ transfer rest) tail =
  L3R61CapturedStep nameEq keyEq actor whole opening component next located native stamp ordinal
    (\land => absurd (trans (sym notLand) land)) transfer (l3r62AppendBlock tests rest tail)
