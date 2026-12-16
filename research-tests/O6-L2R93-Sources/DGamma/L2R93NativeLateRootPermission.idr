module DGamma.L2R93NativeLateRootPermission

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.L2R93PacketEdgeDictionaries

%default total
%unbound_implicits off

||| Invert the located Root's existing checked result. This supplies the
||| endpoint guard under that edge's own dictionaries, without a new trial.
export
0 nativeLateRootPermission : {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (root : Nat) -> (moving : Component Bool (\_ => Unit) Unit String) -> (edge : Transition a b) ->
  (0 action : transitionAction edge = OInsert root Root moving) ->
  rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) (snd (packetEdgeDictionaries edge)) moving a = True
nativeLateRootPermission {a = MkSystemState ambient cells} {b} root moving (Fired ne ke op tag actual) action =
  case foreignInsertPlanView ne ke root Root moving ambient cells tag b
    (checkedActionProjects ne ke (OInsert root Root moving) (MkSystemState ambient cells) b tag checked) of
    MkForeignInsertPlanView _ guards => tailPermission
      (parentPresent @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} Root cells)
      (rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) ke moving (MkSystemState ambient cells)) guards
  where
    0 checked : checkedApplyAction @{ne} @{ke} (OInsert root Root moving) (MkSystemState ambient cells) = Just (tag, b)
    checked = replace {p = \act => checkedApplyAction @{ne} @{ke} act (MkSystemState ambient cells) = Just (tag, b)} action actual

    0 tailPermission : (parent, provisions : Bool) -> (0 both : (parent && provisions) = True) -> provisions = True
    tailPermission True _ both = both
    tailPermission False _ both = case both of Refl impossible
