module DGamma.L2R18HistoryCut

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R10PhaseScan
import DGamma.L2R11PhaseDecode
import DGamma.L2R15PhaseHistory
import Data.Bool
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| A lifecycle strictly inside the authentic prefix BEFORE the release.
||| The constructor retains the actual edge and its action proofs.
public export
data EarlierNativeLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  (actor : name) -> {first, end : SystemState name key value world error} ->
  Transitions first end -> Type where
  EarlierLifeHere : {name, key, world, error : Type} -> {value : key -> Type} ->
    {actor : name} -> {first, middle, end : SystemState name key value world error} ->
    (step : Transition first middle) -> (rest : Transitions middle end) ->
    (0 lifecycle : isLifecycleAction (transitionAction step) = True) ->
    (0 owned : actionOwner (transitionAction step) = actor) ->
    EarlierNativeLife actor (MoreTransitions step rest)
  EarlierLifeThere : {name, key, world, error : Type} -> {value : key -> Type} ->
    {actor : name} -> {first, middle, end : SystemState name key value world error} ->
    (step : Transition first middle) -> {rest : Transitions middle end} ->
    EarlierNativeLife actor rest -> EarlierNativeLife actor (MoreTransitions step rest)

||| Splits only the prefix preceding the actual release. The suffix of that
||| prefix begins just after the last reset and includes an earlier life.
public export
record NativeHistoryCut
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (actor : name)
  {first, releaseSource : SystemState name key value world error}
  (beforeRelease : Transitions first releaseSource) where
  constructor MkNativeHistoryCut
  historyStart : SystemState name key value world error
  historyOutside : Transitions first historyStart
  historyInside : Transitions historyStart releaseSource
  0 historySplit : appendTransitions historyOutside historyInside = beforeRelease
  0 historyOwned : ActorLifecycleOnlyExtended nameEq actor historyInside
  0 historyEarlierLife : EarlierNativeLife actor historyInside
