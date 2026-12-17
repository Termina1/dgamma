module DGamma.CP5L3R23StampStep

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionInactiveInvariant
import DGamma.CP4DeletionRetainedAction
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a live stamp across one real action. An own insert is ruled out
||| by actual source lookup; precisely an own remove stops preservation.
public export
0 l3r23StampStep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (child : name) -> (stamp : RegistrationGeneration name) ->
  (site : Nat) -> (live : GenerationEnvironment name) ->
  (before, afterState : SystemState name key value world error) ->
  (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} child (registry before) = Just cell ->
  lookupCurrentGeneration @{nameEq} child live = Just stamp ->
  (op : Action name key value world error) -> (tag : RuleTag) ->
  applyAction @{nameEq} @{keyEq} op before = Just (tag, afterState) ->
  Either
    (lookupCurrentGeneration @{nameEq} child (advanceGenerationEnvironment @{nameEq} site op live) = Just stamp,
     Not (op = ORemove child))
    (op = ORemove child)
l3r23StampStep {name} {key} {world} {error} {value}
  nameEq keyEq child stamp site live before afterState cell present stamped op tag equation =
    case decEq @{nameEq} child (actionOwner op) of
      No other => Left (trans (lookupAdvanceGenerationOther nameEq site op child other live) stamped,
        \removed => other (sym (cong actionOwner removed)))
      Yes own => advanceOwn op (sym own) equation
  where
    0 advanceOwn : (action : Action name key value world error) -> actionOwner action = child ->
      applyAction @{nameEq} @{keyEq} action before = Just (tag, afterState) ->
      Either
        (lookupCurrentGeneration @{nameEq} child (advanceGenerationEnvironment @{nameEq} site action live) = Just stamp,
         Not (action = ORemove child))
        (action = ORemove child)
    advanceOwn (OInsert actor parent component) same raw =
      void (nothingIsNotJust (trans (sym (successfulInsertAbsent nameEq keyEq actor parent component before afterState tag raw))
        (trans (cong (\owner => lookupFiber @{nameEq} owner (registry before)) same) present)))
    advanceOwn (ORemove actor) same _ = Right (cong ORemove same)
    advanceOwn (ORetire _) _ _ = Left (stamped, \removed => case removed of Refl impossible)
    advanceOwn (LBegin _) _ _ = Left (stamped, \removed => case removed of Refl impossible)
    advanceOwn (LAdvance _) _ _ = Left (stamped, \removed => case removed of Refl impossible)
    advanceOwn (LDivert _) _ _ = Left (stamped, \removed => case removed of Refl impossible)
    advanceOwn (LLeave _) _ _ = Left (stamped, \removed => case removed of Refl impossible)
    advanceOwn (LUnload _) _ _ = Left (stamped, \removed => case removed of Refl impossible)
