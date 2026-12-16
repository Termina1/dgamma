module DGamma.CP5L3R48AdvanceRead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48StageYield
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Readback of one checked Advance at a literally looked-up Reloading row.
||| Empty Finish does not push an inverse; the other two successful cases
||| push the inverse from the actual stage, distinguishing last from Iter.
public export
record L3R48AdvanceRead
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key) (actor : name)
  (before, afterState : SystemState name key value world error)
  (component : Component key value world error) (parent : Parent name) (bit : Bool)
  (table : OwnedTable key value (componentProvisions component))
  (accum : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component))
  (view : View name (dependencies (componentDependencies component)))
  (remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)))
  (tag : RuleTag) where
  constructor MkL3R48AdvanceRead
  0 advanceRead : Either
    ((Either (tag = LRaiseTag) (tag = LDivertTag)), unloadingEndpoint @{nameEq} actor afterState = True)
    (Either
      (remaining = [], tag = LFinishTag,
       lookupFiber @{nameEq} actor (registry afterState) = Just (MkFiber component parent bit table (Active accum view)))
      (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component) **
       rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) **
       yielded : L3R48StageYield nameEq keyEq before component table view step **
       (remaining = step :: rest,
        Either
          (rest = [], tag = LFinishTag, lookupFiber @{nameEq} actor (registry afterState) =
            Just (MkFiber component parent bit (localTable (stageAfter yielded))
              (Active (pushLocalUndo @{keyEq} (componentProvisions component) accum (stageInverse yielded)) view)))
          (next : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component) **
           more : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) **
           (rest = next :: more, tag = LIterTag, lookupFiber @{nameEq} actor (registry afterState) =
             Just (MkFiber component parent bit (localTable (stageAfter yielded))
               (Reloading rest (pushLocalUndo @{keyEq} (componentProvisions component) accum (stageInverse yielded)) view)))))))
