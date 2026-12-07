module DGamma.L2R19IndexedCore

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ActorLifecycleOnlyExtended
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect a position of the indexed native spine, not an independently
||| supplied word. The lookup never changes either native state index.
public export
nativeActionAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, last : SystemState name key value world error} ->
  Nat -> Transitions first last -> Maybe (Action name key value world error)
nativeActionAt _ NoTransitions = Nothing
nativeActionAt Z (MoreTransitions (Fired _ _ action _ _) _) = Just action
nativeActionAt (S position) (MoreTransitions _ rest) = nativeActionAt position rest

||| The dependent prefix is traversed physically; the same suffix and
||| position then determine the observation in the concatenated spine.
export
0 nativeActionAtAfterPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, last : SystemState name key value world error} ->
  (pre : Transitions first middle) -> (tail : Transitions middle last) -> (position : Nat) ->
  nativeActionAt (transitionCount pre + position) (appendTransitions pre tail) = nativeActionAt position tail
nativeActionAtAfterPrefix NoTransitions tail position = Refl
nativeActionAtAfterPrefix (MoreTransitions _ rest) tail position = nativeActionAtAfterPrefix rest tail position

||| The observed action is the very located native edge, even if an
||| additional continuation follows the entire occurrence's original spine.
export
0 nativeActionAtLocated : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, last : SystemState name key value world error} ->
  {trace : Transitions first middle} -> (action : Action name key value world error) ->
  (location : LocatedActionOccurrence action trace) -> (tail : Transitions middle last) ->
  nativeActionAt (locatedActionOrdinal location) (appendTransitions trace tail) = Just action
nativeActionAtLocated action (MkLocatedActionOccurrence source target pre (Fired ne ke actual tag fired) post observed split) tail =
  trans (cong (nativeActionAt (transitionCount pre))
    (trans (cong (\segment => appendTransitions segment tail) (sym split))
      (appendTransitionsAssociative pre (MoreTransitions (Fired ne ke actual tag fired) post) tail)))
    (trans (cong (\position => nativeActionAt position
      (appendTransitions pre (MoreTransitions (Fired ne ke actual tag fired) (appendTransitions post tail))))
      (sym (plusZeroRightNeutral (transitionCount pre))))
      (trans (nativeActionAtAfterPrefix pre (MoreTransitions (Fired ne ke actual tag fired) (appendTransitions post tail)) 0)
        (cong Just observed)))

||| Root birth only. Child ownership still comes from the actual extended
||| grammar, in particular the source lookup for Retire and Remove.
public export
isNativeRootBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> Bool
isNativeRootBirth (OInsert _ Root _) = True
isNativeRootBirth _ = False
