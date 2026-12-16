module DGamma.L2R113NativePayloadPath

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R112NativeInput
import DGamma.L2R112LiteralPayloadStep

%default total
%unbound_implicits off

||| Finite paths of the literal R111 relation. Adjacent steps share the
||| entire native input, including its availability and initial proofs.
public export
data NativePayloadPath : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} -> {0 initial : SystemState name key value world error} ->
  (0 ne : DecEq name) -> (0 ke : DecEq key) -> (0 owner, child : name) ->
  (0 source, terminal : NativeInput initialName initialKey initial) -> (0 successes : Nat) -> Type where
  NativePathDone : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
    {0 initial : SystemState name key value world error} -> {0 input : NativeInput initialName initialKey initial} ->
    NativePayloadPath ne ke owner child input input Z
  NativePathNext : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
    {0 initial : SystemState name key value world error} ->
    {0 source, next, terminal : NativeInput initialName initialKey initial} -> {0 successes : Nat} ->
    (slot : Nat) -> LiteralPayloadStep ne ke owner child source slot next ->
    NativePayloadPath ne ke owner child next terminal successes ->
    NativePayloadPath ne ke owner child source terminal (S successes)
