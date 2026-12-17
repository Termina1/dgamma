module DGamma.L2R108ReadChosenCell

import Data.DPair
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R72RuleCode
import DGamma.L2R72RuleDecode
import DGamma.L2R72RuleCodeRoundTrip
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketExpectedTag
import DGamma.L2R108ChosenAction
import DGamma.L2R108DecChosenAction
import DGamma.L2R108ChosenPayload
import DGamma.L2R108EmptyPayload
import DGamma.L2R108ReadEmptyPayload
import DGamma.L2R108ChosenCell
import DGamma.L2R108ChosenCellRefusal

%default total
%unbound_implicits off

||| Inspect Fired; do not re-evaluate the original action.
export
readChosenCell : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, b : SystemState name key value world error} ->
  (owner, child : name) -> (slot : PacketSlot) -> (edge : Transition a b) ->
  Either (ChosenCellRefusal owner child slot edge) (ChosenCell owner child slot edge)
readChosenCell {a} {b} owner child slot (Fired ne ke op tag checked) =
  case decChosenAction ne owner child slot op of
    No wrong => Left (WrongAction wrong)
    Yes form => case decEq @{the (DecEq Nat) %search} (ruleCode tag) (ruleCode (packetExpectedTag slot)) of
      No wrong => Left (WrongTag form (\same => wrong (cong ruleCode same)))
      Yes match => readPayload slot op form
        (justInjective (trans (sym (ruleCodeRoundTrip tag))
          (trans (cong ruleDecode match) (ruleCodeRoundTrip (packetExpectedTag slot))))) checked
  where
    readPayload : (at : PacketSlot) -> (label : Action name key value world error) ->
      (form : ChosenAction owner child at label) -> (0 rule : tag = packetExpectedTag at) ->
      (0 ran : checkedApplyAction @{ne} @{ke} label a = Just (tag, b)) ->
      Either (ChosenCellRefusal owner child at (Fired {before = a} {afterState = b} ne ke label tag ran))
        (ChosenCell owner child at (Fired {before = a} {afterState = b} ne ke label tag ran))
    readPayload ChildBirth _ (ChosenBirth {comp}) rule ran = case readEmptyPayload comp of
      Left (Element () wrong) => Left (WrongPayload (ChosenBirth {comp}) rule wrong)
      Right empty => Right (MkChosenCell (ChosenBirth {comp}) rule empty)
    readPayload OwnerBegin _ ChosenBegin rule ran = Right (MkChosenCell ChosenBegin rule ())
    readPayload OwnerFinish _ ChosenFinish rule ran = Right (MkChosenCell ChosenFinish rule ())
    readPayload ChildRetire _ ChosenRetire rule ran = Right (MkChosenCell ChosenRetire rule ())
    readPayload ChildRemove _ ChosenRemove rule ran = Right (MkChosenCell ChosenRemove rule ())
