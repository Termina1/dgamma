module DGamma.R223Lockstep

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R222SerialCheckedReplay
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native runs visit the same before/after states at each physical step.
||| The two step witnesses are retained separately, and only their action
||| and rule tag are compared. No equality of Fired proof terms is implied.
public export
data NativeLockstep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, leftEnd, rightEnd : SystemState name key value world error} ->
  Transitions first leftEnd -> Transitions first rightEnd -> Type where
  NativeTogetherEnd : NativeLockstep NoTransitions NoTransitions
  NativeTogether :
    {name, key, world, error : Type} -> {value : key -> Type} ->

    {first, middle, leftEnd, rightEnd : SystemState name key value world error} ->
    (left : Transition first middle) -> (right : Transition first middle) ->
    (ls : Transitions middle leftEnd) -> (rs : Transitions middle rightEnd) ->
    (0 sameAction : transitionAction left = transitionAction right) ->
    (0 sameTag : transitionTag left = transitionTag right) ->
    NativeLockstep ls rs ->
    NativeLockstep (MoreTransitions left ls) (MoreTransitions right rs)
