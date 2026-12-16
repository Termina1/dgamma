module DGamma.L2R23ChainWord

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

%default total
%unbound_implicits off

||| Executable labels of the actual checked chain, independently of any
||| particular availability reification of that chain.
public export
chainWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, last : SystemState name key value world error} ->
  Transitions first last -> List (Action name key value world error)
chainWord NoTransitions = []
chainWord (MoreTransitions (Fired ne ke action tag checked) later) = action :: chainWord later

||| Every availability reification reads the same indexed labels. No
||| comparison of availability proofs or erased transition fields is made.
export
0 trailChainWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  nativeActionWord trail = chainWord trace
trailChainWord (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) = Refl
trailChainWord (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke a tag check) rest later) =
  cong (a ::) (trailChainWord later)

||| Append on the exact native indices, not a reconstruction of trails.
export
0 chainWordAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, center, last : SystemState name key value world error} ->
  (front : Transitions first center) -> (tail : Transitions center last) ->
  chainWord (appendTransitions front tail) = chainWord front ++ chainWord tail
chainWordAppend NoTransitions tail = Refl
chainWordAppend (MoreTransitions (Fired ne ke action tag checked) later) tail = cong (action ::) (chainWordAppend later tail)
