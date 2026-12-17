module DGamma.CP5L3R61CloseFromUnloading

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48UnloadingHop
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a real Unloading row as far as the first close. The final state
||| need only cease to be Unloading: a later reactivation is not excluded.
||| Preserve the stored undo literally to the pre-Unload lookup.
public export
0 l3r61CloseFromUnloading :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last : SystemState name key value world error} -> (tape : Transitions first last) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) -> (outcome : Maybe error) ->
  (0 found : lookupFiber @{nameEq} actor (registry first) = Just (MkFiber component parent bit table (Unloading undo view outcome))) ->
  (0 ended : unloadingEndpoint @{nameEq} actor last = False) ->
  (pickedClose : FirstClosingResult name key world error value nameEq keyEq actor tape **
   endBit : Bool ** lookupFiber @{nameEq} actor (registry (closingBefore pickedClose)) =
     Just (MkFiber component parent endBit table (Unloading undo view outcome)))
l3r61CloseFromUnloading nameEq _ actor {last} NoTransitions AlignedEnd _ _ _ _ _ _ _ found ended =
  void (uninhabited (trans (sym ended) (the (unloadingEndpoint @{nameEq} actor last = True) (rewrite found in Refl))))
l3r61CloseFromUnloading nameEq keyEq actor (MoreTransitions _ _) (AlignedStep {first} {middle} action tag checked rest alignedTail)
    component parent bit table undo view outcome found ended =
  case installationEvolutionStep nameEq keyEq actor action tag first middle checked of
    ClosedInstallation =>
      (MkFirstClosingResult first middle NoTransitions (InstalledEnd installedHere) (MkUnloadStep checked) rest Refl ** bit ** found)
    RemainedInstalled stepSource stepTarget =>
      case l3r48UnloadingHop nameEq keyEq actor first middle action tag checked stepSource stepTarget component parent bit table undo view outcome found of
        (nextBit ** nextFound) => case l3r61CloseFromUnloading nameEq keyEq actor rest alignedTail component parent nextBit table undo view outcome nextFound ended of
          (MkFirstClosingResult pre afterState beforeClose installedBefore closeStep afterClose split ** endBit ** endFound) =>
            (MkFirstClosingResult pre afterState (MoreTransitions (Fired nameEq keyEq action tag checked) beforeClose)
              (InstalledStep action tag checked beforeClose stepSource installedBefore) closeStep afterClose
              (cong (MoreTransitions (Fired nameEq keyEq action tag checked)) split) ** endBit ** endFound)
    RemainedUninstalled stepSource _ => void (uninhabited (trans (sym stepSource) installedHere))
    OpenedInstallation => case lBeginBoundary nameEq keyEq actor first middle LBeginTag checked of
      (_, sourceFalse, _) => void (uninhabited (trans (sym sourceFalse) installedHere))
  where
    0 installedHere : installedAt @{nameEq} actor first = True
    installedHere = installedAtFound nameEq actor first (MkFiber component parent bit table (Unloading undo view outcome)) found
