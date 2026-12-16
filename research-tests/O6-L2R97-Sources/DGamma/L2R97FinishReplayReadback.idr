module DGamma.L2R97FinishReplayReadback

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R71FinishPlan

%default total
%unbound_implicits off

||| Read back the reached Finish using the exact payloads named by the
||| original observed plan. The effect branch has the original capability,
||| same ambient/owned input, actual result and undo, and same target view.
public export
0 FinishReplayReadback : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 ambient : Unit} -> {0 cells : Registry Nat Bool (\_ => Unit) Unit String} ->
  {0 row : Fiber Nat Bool (\_ => Unit) Unit String} ->
  {0 oldAfter : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (0 plan : FinishPlan ne ke 2 ambient cells row oldAfter) ->
  (0 current, next : SystemState Nat Bool (\_ => Unit) Unit String) -> Type
FinishReplayReadback {ne} {ke} (EmptyFinishPlan {comp} {parent} {flag} {table} {acc} view _ _) current next =
  (targetMatches @{ne} (targetFiber @{ne} @{ke}
    (MkFiber comp parent flag table (Reloading [] acc view)) (registry current)) view = True,
   next = MkSystemState (worldState current) (replaceBinding @{ne} 2 (MkFiber comp parent flag table (Active acc view)) (registry current)))
FinishReplayReadback {ne} {ke} {ambient} (EffectFinishPlan {comp} {parent} {flag} {table} {acc} step view capability result undo _ _ _ _)
    current next =
  (resolveCommittedValues @{ne} @{ke} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      (dependencies (componentDependencies comp)) view (registry current) = Just capability,
   MkLocalState (worldState current) (restrictOwnedPreservingOrder @{ke} (componentProvisions comp) (ownedValues table)) =
      MkLocalState ambient (restrictOwnedPreservingOrder @{ke} (componentProvisions comp) (ownedValues table)),
   runStepEffect step capability
     (MkLocalState (worldState current) (restrictOwnedPreservingOrder @{ke} (componentProvisions comp) (ownedValues table))) = Right (result, undo),
   targetMatches @{ne} (targetFiber @{ne} @{ke}
     (MkFiber comp parent flag table (Reloading [step] acc view)) (registry current)) view = True,
   next = MkSystemState (localWorld result) (replaceBinding @{ne} 2
     (MkFiber comp parent flag (localTable result) (Active (pushLocalUndo @{ke} (componentProvisions comp) acc undo) view)) (registry current)))
