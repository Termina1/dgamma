module DGamma.L2R113PayloadSuccessor

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R112NativeInput
import DGamma.L2R112LiteralPayloadStep

%default total
%unbound_implicits off

||| Successor first for Accessible: every literal edge descends from its
||| source to its reached input, at any supplied physical ordinal.
public export
0 PayloadSuccessor : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child : name) ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} -> {0 initial : SystemState name key value world error} ->
  (next, source : NativeInput initialName initialKey initial) -> Type
PayloadSuccessor ne ke owner child next source = Exists {type = Nat}
  (\slot => LiteralPayloadStep ne ke owner child source slot next)
