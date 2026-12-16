module DGamma.L2R112PayloadRun

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R111RequestedPayloadResult
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112NativeInput
import DGamma.L2R112AdvanceNative
import DGamma.L2R112RequestPayload
import DGamma.L2R112ChildSite
import DGamma.L2R112IsPayloadRefusal

%default total
%unbound_implicits off

||| A non-absent run from an actual cursor. A node is exactly the one
||| literal R111 value at the sole possible ordinal; every recursive
||| edge starts at the native successor, with the Child cursor advanced.
public export
data PayloadRun : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} -> {0 initial : SystemState name key value world error} ->
  (0 ne : DecEq name) -> (0 ke : DecEq key) -> (0 owner, child : name) ->
  (0 source : NativeInput initialName initialKey initial) -> (0 j : Nat) ->
  (0 terminal : NativeInput initialName initialKey initial) -> (0 endChild, successes : Nat) -> Type where
  PayloadStopped : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
    {0 initial : SystemState name key value world error} -> {0 input : NativeInput initialName initialKey initial} -> {0 j : Nat} ->
    (0 anchor : ChildSite (tape input) child j) ->
    (answer : RequestedPayloadResult ne ke initialName initialKey owner child (availability input) (j + 5)) ->
    (0 refused : IsPayloadRefusal answer) -> (0 literal : requestPayload ne ke owner child input (j + 5) = answer) ->
    PayloadRun ne ke owner child input j input j Z
  PayloadAdvanced : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
    {0 initial : SystemState name key value world error} -> {0 input, end : NativeInput initialName initialKey initial} ->
    {0 j, endChild, successes : Nat} -> (0 anchor : ChildSite (tape input) child j) ->
    (hit : RootBirthAt (tape input) (j + 5)) -> (five : FiveBeforeBirth hit) ->
    (success : RequestedPayloadSuccess ne ke initialName initialKey owner child hit five (availability input)) ->
    (0 literal : requestPayload ne ke owner child input (j + 5) = RequestedReached hit five success) ->
    PayloadRun ne ke owner child (advanceNative input success) (S j) end endChild successes ->
    PayloadRun ne ke owner child input j end endChild (S successes)
