module DGamma.L2R29PhysicalWord

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Pure word surgery at a caller-supplied physical cut. On an out-of-range
||| cut this is the identity; admittedRise independently excludes that case.
public export
swapAdjacentAt : {a : Type} -> Nat -> List a -> List a
swapAdjacentAt Z (one :: two :: rest) = two :: one :: rest
swapAdjacentAt Z word = word
swapAdjacentAt (S cut) (label :: rest) = label :: swapAdjacentAt cut rest
swapAdjacentAt (S cut) [] = []

export
0 swapAtActualPrefix : {a : Type} -> (pre : List a) -> (one, two : a) -> (post : List a) ->
  swapAdjacentAt (length pre) (pre ++ one :: two :: post) = pre ++ two :: one :: post
swapAtActualPrefix [] one two post = Refl
swapAtActualPrefix (label :: pre) one two post = cong (label ::) (swapAtActualPrefix pre one two post)

||| Use the two native word equations only, with no equality of native cuts.
export
0 moveUpdatesPhysicalWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, oldLast, newLast : SystemState name key value world error} ->
  {old : Transitions initial oldLast} -> {new : Transitions initial newLast} ->
  {oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old} ->
  {newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  (step : AdmittedDistanceMove name key world error value ne ke oldTrail newTrail) ->
  (cut : Nat) -> (0 atCut : length (prefixWord step) = cut) ->
  nativeActionWord newTrail = swapAdjacentAt cut (nativeActionWord oldTrail)
moveUpdatesPhysicalWord step cut atCut = trans (newWordExact step)
  (trans (sym (swapAtActualPrefix (prefixWord step) (crossedAction step)
    (OInsert (movedRoot step) Root (movedComponent step)) (suffixWord step)))
    (cong2 swapAdjacentAt atCut (sym (oldWordExact step))))

||| The two labels are read from the true native word, not from its mask.
export
0 pairAfterPrefix : {a : Type} -> (pre : List a) -> (one, two : a) -> (post : List a) ->
  take 2 (drop (length pre) (pre ++ one :: two :: post)) = [one, two]
pairAfterPrefix [] one two post = Refl
pairAfterPrefix (_ :: pre) one two post = pairAfterPrefix pre one two post

export
0 movedPairAtPhysicalCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, oldLast, newLast : SystemState name key value world error} ->
  {old : Transitions initial oldLast} -> {new : Transitions initial newLast} ->
  {oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old} ->
  {newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  (step : AdmittedDistanceMove name key world error value ne ke oldTrail newTrail) ->
  (cut : Nat) -> (0 atCut : length (prefixWord step) = cut) ->
  take 2 (drop cut (nativeActionWord oldTrail)) = [crossedAction step, OInsert (movedRoot step) Root (movedComponent step)]
movedPairAtPhysicalCut step cut atCut = trans
  (cong2 (\slot, word => take 2 (drop slot word)) (sym atCut) (oldWordExact step))
  (pairAfterPrefix (prefixWord step) (crossedAction step)
    (OInsert (movedRoot step) Root (movedComponent step)) (suffixWord step))
