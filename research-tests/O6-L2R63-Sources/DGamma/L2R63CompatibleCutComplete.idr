module DGamma.L2R63CompatibleCutComplete

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R63FirstCompatibleCut

%default total
%unbound_implicits off

||| Completeness at a least compatible position on the real prefix.
||| The executable selector cannot skip it or return a later position.
export
0 compatibleCutComplete : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (component : Component key value world error) ->
  {0 first, last : SystemState name key value world error} -> {0 tape : Transitions first last} ->
  (trail : AvailabilityTrace name key world error value tape) -> (slot : Nat) ->
  (0 good : rootCutCompatible name key world error value ne ke component slot trail = True) ->
  (0 prior : (i : Nat) -> (0 strict : LT i slot) -> rootCutCompatible name key world error value ne ke component i trail = False) ->
  firstCompatibleCut ne ke component trail = Just slot
compatibleCutComplete ne ke component (AvailabilityEnd _) Z good prior = rewrite good in Refl
compatibleCutComplete ne ke component (AvailabilityEnd _) (S _) Refl prior impossible
compatibleCutComplete ne ke component trail@(AvailabilityStep state (Fired cn ck act tag checked) rest tail) Z good prior = rewrite good in Refl
compatibleCutComplete ne ke component trail@(AvailabilityStep state (Fired cn ck act tag checked) rest tail) (S slot) good prior =
  rewrite prior 0 (LTESucc LTEZero) in
  cong (map S) (compatibleCutComplete ne ke component tail slot good (\earlier, less => prior (S earlier) (LTESucc less)))
