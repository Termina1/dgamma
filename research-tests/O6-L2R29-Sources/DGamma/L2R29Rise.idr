module DGamma.L2R29Rise

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R19IndexedCore
import DGamma.L2R28MoveInventory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| A bounded physical False/True adjacency in a binary word.
public export
data RiseAt : Nat -> List Bool -> Type where
  RiseHere : {tailBits : List Bool} -> RiseAt 0 (False :: True :: tailBits)
  RiseThere : {slot : Nat} -> {bit : Bool} -> {rest : List Bool} ->
              RiseAt slot rest -> RiseAt (S slot) (bit :: rest)

||| Follow the actual prefix, rather than enumerate candidate action words.
export
0 mappedPrefixRise : {a : Type} -> (test : a -> Bool) ->
  (pre : List a) -> (crossed, born : a) -> (post : List a) ->
  (0 before : test crossed = False) -> (0 afterBit : test born = True) ->
  RiseAt (length pre) (map test (pre ++ crossed :: born :: post))
mappedPrefixRise test [] crossed born post before afterBit =
  rewrite before in rewrite afterBit in RiseHere
mappedPrefixRise test (_ :: pre) crossed born post before afterBit =
  RiseThere (mappedPrefixRise test pre crossed born post before afterBit)

||| Every old admitted move selects a real rise at its physical prefix length.
export
0 admittedRise : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, oldLast, newLast : SystemState name key value world error} ->
  {old : Transitions initial oldLast} -> {new : Transitions initial newLast} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old} ->
  {newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new} ->
  (step : AdmittedDistanceMove name key world error value ne ke oldTrail newTrail) ->
  RiseAt (length (prefixWord step)) (map isNativeRootBirth (nativeActionWord oldTrail))
admittedRise step = rewrite oldWordExact step in
  mappedPrefixRise isNativeRootBirth (prefixWord step) (crossedAction step)
    (OInsert (movedRoot step) Root (movedComponent step)) (suffixWord step)
    (crossingNotRoot (crossingAdmitted step)) Refl
