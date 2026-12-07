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
