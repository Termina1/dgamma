module DGamma.L2R65OccupiedCutLeast

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R32ProductionCut
import DGamma.L2R63NativePrefixAvailability
import DGamma.L2R63FirstCompatibleCut
import DGamma.L2R63CompatibleCutComplete

%default total
%unbound_implicits off

||| If the last pre-birth edge starts with an occupied declaration and
||| ends free, that very successor is the least compatible cut. Earlier
||| transient free cuts do not suffice: they must cross the occupied cut.
export
0 occupiedCutLeast : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (component : Component key value world error) ->
  {first, before, after : SystemState name key value world error} ->
  (past : Transitions first before) -> (lastStep : Transition before after) ->
  (0 occupied : rootDeclaredProvisionsFree name key world error value ke component before = False) ->
  (0 cleared : rootDeclaredProvisionsFree name key world error value ke component after = True) ->
  (firstCompatibleCut ne ke component (nativePrefixAvailability (appendTransitions past (MoreTransitions lastStep NoTransitions))) =
      Just (S (transitionCount past)),
   rootCutCompatible name key world error value ne ke component (S (transitionCount past))
      (nativePrefixAvailability (appendTransitions past (MoreTransitions lastStep NoTransitions))) = True,
   (candidate : Nat) -> (0 strict : LT candidate (S (transitionCount past))) ->
     rootCutCompatible name key world error value ne ke component candidate
      (nativePrefixAvailability (appendTransitions past (MoreTransitions lastStep NoTransitions))) = False)
occupiedCutLeast {name} {key} {value} {world} {error} ne ke component {first} {before} {after} past lastStep occupied cleared =
  (compatibleCutComplete ne ke component (nativePrefixAvailability history) (S (transitionCount past)) (terminal past) early,
   terminal past, early)
  where
    0 history : Transitions first after
    history = appendTransitions past (MoreTransitions lastStep NoTransitions)

    0 mirror : {a, b : SystemState name key value world error} -> (run : Transitions a b) ->
      nativePrefixAvailability run = productionTape run
    mirror NoTransitions = Refl
    mirror {a} (MoreTransitions edge rest) = cong (AvailabilityStep a edge rest) (mirror rest)

    0 denied : (last : Transition before after) ->
      rootCutCompatible name key world error value ne ke component 0 (productionTape (MoreTransitions last NoTransitions)) = False
    denied (Fired cn ck action tag checked) = rewrite occupied in Refl

    0 terminal : {a : SystemState name key value world error} -> (lead : Transitions a before) ->
      rootCutCompatible name key world error value ne ke component (S (transitionCount lead))
        (nativePrefixAvailability (appendTransitions lead (MoreTransitions lastStep NoTransitions))) = True
    terminal NoTransitions = cleared
    terminal (MoreTransitions edge rest) = terminal rest

    0 early : (candidate : Nat) -> (0 strict : LT candidate (S (transitionCount past))) ->
      rootCutCompatible name key world error value ne ke component candidate (nativePrefixAvailability history) = False
    early candidate (LTESucc beforeOrAt) =
      trans (cong (rootCutCompatible name key world error value ne ke component candidate) (mirror history))
        (productionCutInheritsFailure ne ke component past (MoreTransitions lastStep NoTransitions)
          (denied lastStep) candidate beforeOrAt)
