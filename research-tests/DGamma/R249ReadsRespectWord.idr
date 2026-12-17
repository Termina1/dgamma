module DGamma.R249ReadsRespectWord

import DGamma.Calculus
import DGamma.CP5RawClosingRankSpike
import DGamma.R249ActionWord

%default total
%unbound_implicits off

||| Equality of complete native request words would identify every physical
||| read, even when the indexed intermediate states or final states differ.
public export
0 r249ReadsRespectWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  (left : Transitions leftFirst leftEnd) -> (right : Transitions rightFirst rightEnd) ->
  r249ActionWord left = r249ActionWord right -> (ordinal : Nat) ->
  rawClosingActionAt name key world error value ordinal left = rawClosingActionAt name key world error value ordinal right
r249ReadsRespectWord NoTransitions NoTransitions same ordinal = Refl
r249ReadsRespectWord NoTransitions (MoreTransitions (Fired ne ke request tag checked) rest) same ordinal = case same of Refl impossible
r249ReadsRespectWord (MoreTransitions (Fired ne ke request tag checked) rest) NoTransitions same ordinal = case same of Refl impossible
r249ReadsRespectWord {name} {key} {world} {error} {value}
    (MoreTransitions (Fired ln lk lhs lt lc) left) (MoreTransitions (Fired rn rk rhs rt rc) right) same Z = cong Just (headSame same)
  where
    0 headSame : {x, y : Action name key value world error} -> {xs, ys : List (Action name key value world error)} ->
      x :: xs = y :: ys -> x = y
    headSame Refl = Refl
r249ReadsRespectWord {name} {key} {world} {error} {value}
    (MoreTransitions (Fired ln lk lhs lt lc) left) (MoreTransitions (Fired rn rk rhs rt rc) right) same (S other) =
  r249ReadsRespectWord left right (tailSame same) other
  where
    0 tailSame : {x, y : Action name key value world error} -> {xs, ys : List (Action name key value world error)} ->
      x :: xs = y :: ys -> xs = ys
    tailSame Refl = Refl
