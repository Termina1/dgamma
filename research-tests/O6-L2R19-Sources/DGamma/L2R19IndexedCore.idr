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

||| Exclude a root birth at ANY physical coordinate inside an owned core.
||| The retained suffix may freely contain births. Core induction pins
||| each observation to a native step and independently indexed grammar.
export
0 nativeOwnedCoreExcludesRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} ->
  {start, end, last : SystemState name key value world error} -> {core : Transitions start end} ->
  (0 grammar : ActorLifecycleOnlyExtended nameEq actor core) ->
  (tail : Transitions end last) -> (position : Nat) -> (root : name) ->
  (component : Component key value world error) ->
  (0 inside : LT position (transitionCount core)) ->
  (0 found : nativeActionAt position (appendTransitions core tail) = Just (OInsert root Root component)) -> Void
nativeOwnedCoreExcludesRoot ExtendedLifecycleEnd tail position root component inside found = absurd inside
nativeOwnedCoreExcludesRoot (ExtendedLifecycleStep (Fired ne ke actual tag ok) rest life owner grammar)
  tail Z root component inside found =
  absurd (trans (sym (cong isLifecycleAction (justInjective found))) life)
nativeOwnedCoreExcludesRoot (ExtendedLifecycleStep step rest life owner grammar)
  tail (S position) root component (LTESucc inside) found =
  nativeOwnedCoreExcludesRoot grammar tail position root component inside found
nativeOwnedCoreExcludesRoot (ExtendedYieldedRegistrationStep (Fired ne ke actual tag ok) rest action grammar)
  tail Z root component inside found =
  absurd (trans (sym (cong isNativeRootBirth action)) (cong isNativeRootBirth (justInjective found)))
nativeOwnedCoreExcludesRoot (ExtendedYieldedRegistrationStep step rest action grammar)
  tail (S position) root component (LTESucc inside) found =
  nativeOwnedCoreExcludesRoot grammar tail position root component inside found
nativeOwnedCoreExcludesRoot (ExtendedChildRetireStep (Fired ne ke actual tag ok) rest child fiber lookup parent action grammar)
  tail Z root component inside found =
  absurd (trans (sym (cong isNativeRootBirth action)) (cong isNativeRootBirth (justInjective found)))
nativeOwnedCoreExcludesRoot (ExtendedChildRetireStep step rest child fiber lookup parent action grammar)
  tail (S position) root component (LTESucc inside) found =
  nativeOwnedCoreExcludesRoot grammar tail position root component inside found
nativeOwnedCoreExcludesRoot (ExtendedChildRemoveStep (Fired ne ke actual tag ok) rest child fiber lookup parent action grammar)
  tail Z root component inside found =
  absurd (trans (sym (cong isNativeRootBirth action)) (cong isNativeRootBirth (justInjective found)))
nativeOwnedCoreExcludesRoot (ExtendedChildRemoveStep step rest child fiber lookup parent action grammar)
  tail (S position) root component (LTESucc inside) found =
  nativeOwnedCoreExcludesRoot grammar tail position root component inside found

||| Localize a global slot between the exact core bounds and rule out a
||| root birth there. An arbitrary same-word trace is not a premise.
export
0 nativeOwnedSpanExcludesRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} ->
  {first, start, end, last : SystemState name key value world error} -> {core : Transitions start end} ->
  (outside : Transitions first start) -> (0 grammar : ActorLifecycleOnlyExtended nameEq actor core) ->
  (tail : Transitions end last) -> (position : Nat) -> (root : name) ->
  (component : Component key value world error) ->
  (0 afterStart : LTE (transitionCount outside) position) ->
  (0 beforeEnd : LT position (transitionCount outside + transitionCount core)) ->
  (0 found : nativeActionAt position (appendTransitions outside (appendTransitions core tail)) =
    Just (OInsert root Root component)) -> Void
nativeOwnedSpanExcludesRoot NoTransitions grammar tail position root component afterStart beforeEnd found =
  nativeOwnedCoreExcludesRoot grammar tail position root component beforeEnd found
nativeOwnedSpanExcludesRoot (MoreTransitions _ rest) grammar tail Z root component afterStart beforeEnd found =
  absurd afterStart
nativeOwnedSpanExcludesRoot (MoreTransitions _ rest) grammar tail (S position) root component
  (LTESucc afterStart) (LTESucc beforeEnd) found =
  nativeOwnedSpanExcludesRoot rest grammar tail position root component afterStart beforeEnd found

||| A global lookup points to the exact located local edge under the
||| checked three-way split, without comparing state names or words.
export
0 nativeActionAtSplitOccurrence : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, start, end, last : SystemState name key value world error} ->
  {core : Transitions start end} -> {global : Transitions first last} ->
  (outside : Transitions first start) -> (tail : Transitions end last) ->
  (0 split : appendTransitions outside (appendTransitions core tail) = global) ->
  (action : Action name key value world error) -> (location : LocatedActionOccurrence action core) ->
  nativeActionAt (transitionCount outside + locatedActionOrdinal location) global = Just action
nativeActionAtSplitOccurrence {core} outside tail split action location =
  trans (cong (nativeActionAt (transitionCount outside + locatedActionOrdinal location)) (sym split))
    (trans (nativeActionAtAfterPrefix outside (appendTransitions core tail) (locatedActionOrdinal location))
      (nativeActionAtLocated action location tail))
