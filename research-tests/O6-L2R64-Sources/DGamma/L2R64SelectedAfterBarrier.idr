module DGamma.L2R64SelectedAfterBarrier

import Data.Bool
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R32ProductionCut
import DGamma.L2R63NativePrefixAvailability
import DGamma.L2R63FirstCompatibleCut
import DGamma.L2R63CompatibleCutSound

%default total
%unbound_implicits off

||| The least-compatible production selector cannot return a cut at or
||| before an intervening native external root input. The barrier need not
||| be the last edge of the checked pre-birth history. This does not claim
||| that the selected cut is fresh, supports activation, or can be replayed.
export
0 selectedAfterBarrier : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (component : Component key value world error) ->
  {first, before, after, end : SystemState name key value world error} ->
  (prior : Transitions first before) -> (barrier : Transition before after) -> (tail : Transitions after end) ->
  (0 external : rootInputAtSource name key world error value ne (transitionAction barrier) before = True) ->
  (slot : Nat) ->
  (0 selected : firstCompatibleCut ne ke component (nativePrefixAvailability (appendTransitions prior (MoreTransitions barrier tail))) = Just slot) ->
  LT (transitionCount prior) slot
selectedAfterBarrier {name} {key} {world} {error} {value} ne ke component {first} {before} {after} {end} prior barrier tail external slot selected =
  case isLTE slot (transitionCount prior) of
    No later => notLTEImpliesGT later
    Yes tooEarly => case compatibleCutSound ne ke component (nativePrefixAvailability history) slot selected of
      (available, _) => absurd (trans (sym available) (blocked tooEarly))
  where
    0 history : Transitions first end
    history = appendTransitions prior (MoreTransitions barrier tail)

    0 mirror : {a, b : SystemState name key value world error} -> (run : Transitions a b) ->
      nativePrefixAvailability run = productionTape run
    mirror NoTransitions = Refl
    mirror {a} (MoreTransitions edge rest) = cong (AvailabilityStep a edge rest) (mirror rest)

    0 headRejects : {a, b, c : SystemState name key value world error} ->
      (edge : Transition a b) -> (rest : Transitions b c) ->
      (0 input : rootInputAtSource name key world error value ne (transitionAction edge) a = True) ->
      rootCutCompatible name key world error value ne ke component 0 (productionTape (MoreTransitions edge rest)) = False
    headRejects {a} (Fired cn ck action tag checked) rest input =
      rewrite input in andFalseFalse (rootDeclaredProvisionsFree name key world error value ke component a)

    0 blocked : (0 early : LTE slot (transitionCount prior)) ->
      rootCutCompatible name key world error value ne ke component slot (nativePrefixAvailability history) = False
    blocked early = trans (cong (rootCutCompatible name key world error value ne ke component slot) (mirror history))
      (productionCutInheritsFailure ne ke component prior (MoreTransitions barrier tail)
        (headRejects barrier tail external) slot early)
