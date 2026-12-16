module DGamma.L2R113PayloadHalt

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R111RequestedPayloadResult
import DGamma.L2R112NativeInput
import DGamma.L2R112RequestPayload
import DGamma.L2R112ChildSite
import DGamma.L2R112IsPayloadRefusal

%default total
%unbound_implicits off

||| Why normalization stopped at this exact reached input. A missing raw
||| Child has no request; a present one retains the entire literal refusal.
public export
data PayloadHalt : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} -> {0 initial : SystemState name key value world error} ->
  (0 ne : DecEq name) -> (0 ke : DecEq key) -> (0 owner, child : name) ->
  (0 terminal : NativeInput initialName initialKey initial) -> Type where
  HaltWithoutTrial : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
    {0 initial : SystemState name key value world error} -> {0 terminal : NativeInput initialName initialKey initial} ->
    (0 absent : (parent : Parent name) -> (payload : Component key value world error) ->
      LocatedActionOccurrence (OInsert child parent payload) (tape terminal) -> Void) ->
    PayloadHalt ne ke owner child terminal
  HaltAtRefusal : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
    {0 initial : SystemState name key value world error} -> {0 terminal : NativeInput initialName initialKey initial} ->
    (j : Nat) -> (0 site : ChildSite (tape terminal) child j) ->
    (answer : RequestedPayloadResult ne ke initialName initialKey owner child (availability terminal) (j + 5)) ->
    (0 refused : IsPayloadRefusal answer) ->
    (0 literal : requestPayload ne ke owner child terminal (j + 5) = answer) ->
    PayloadHalt ne ke owner child terminal
