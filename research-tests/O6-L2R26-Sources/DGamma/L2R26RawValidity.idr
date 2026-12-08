module DGamma.L2R26RawValidity

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R19Root5Passage
import DGamma.L2R25AnchorInitialization
import DGamma.L2R26RawSource
import Decidable.Equality

%default total
%unbound_implicits off

||| Validity at each actual target under the dictionaries of that native
||| edge. Unlike endpoint equality this certificate retains every cut.
public export
data MonitorTargets : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> Transitions first last -> Type where
  MonitorEmpty : {name, key, world, error : Type} -> {value : key -> Type} ->
    {state : SystemState name key value world error} -> MonitorTargets (NoTransitions {state})
  MonitorNext : {name, key, world, error : Type} -> {value : key -> Type} ->
    {first, mid, last : SystemState name key value world error} -> {later : Transitions mid last} ->
    (edge : Transition first mid) -> (0 valid : TransitionTargetValid edge) -> MonitorTargets later -> MonitorTargets (MoreTransitions edge later)

||| Read each actual evaluator target-admission fact in chronological order.
export
0 monitorEveryNativeTarget : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> (run : Transitions first last) -> MonitorTargets run
monitorEveryNativeTarget NoTransitions = MonitorEmpty
monitorEveryNativeTarget (MoreTransitions edge later) = MonitorNext edge (checkedTransitionTargetValid edge) (monitorEveryNativeTarget later)

||| The old source premise at literal empty and all thirteen of its native
||| targets, not a purported validity judgment on a rebuilt raw word.
export
0 wholeRawNativeValidity : (registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (initializerState 0) = True,
  MonitorTargets checkedWholeRawTrace)
wholeRawNativeValidity = (rawOriginValid, monitorEveryNativeTarget checkedWholeRawTrace)
