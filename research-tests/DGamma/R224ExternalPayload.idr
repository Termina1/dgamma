module DGamma.R224ExternalPayload

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Core
import DGamma.Coeffects
import DGamma.R222MacroOccurrence
import DGamma.R222SerialCheckedReplay
import DGamma.R224PrefixReplay
import Data.List
import Data.Nat
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Keep the full component value on a root OInsert, not the root name.
||| Child registrations, retire/remove and lifecycle contribute nothing.
public export
rootBirthComponentHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> List (Component key value world error)
rootBirthComponentHead (OInsert _ Root component) = [component]
rootBirthComponentHead (OInsert _ (ChildOf _) _) = []
rootBirthComponentHead (ORetire _) = []
rootBirthComponentHead (ORemove _) = []
rootBirthComponentHead (LBegin _) = []
rootBirthComponentHead (LAdvance _) = []
rootBirthComponentHead (LDivert _) = []
rootBirthComponentHead (LLeave _) = []
rootBirthComponentHead (LUnload _) = []

public export
rootBirthComponents : {name, key, world, error : Type} -> {value : key -> Type} ->
  List (Action name key value world error) -> List (Component key value world error)
rootBirthComponents [] = []
rootBirthComponents (action :: rest) = rootBirthComponentHead action ++ rootBirthComponents rest

||| Observe the actual native edge at the head of the trace.
export
0 rootBirthComponentStep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {start, middle, end : SystemState name key value world error} ->
  (step : Transition start middle) -> (rest : Transitions middle end) ->
  rootBirthComponents (macroNativeWord (MoreTransitions step rest)) =
    rootBirthComponentHead (transitionAction step) ++ rootBirthComponents (macroNativeWord rest)
rootBirthComponentStep (Fired _ _ _ _ _) rest = Refl
